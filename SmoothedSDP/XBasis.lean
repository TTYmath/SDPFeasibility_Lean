import SmoothedSDP.XCoordinates
import SmoothedSDP.BoxDescription
import SmoothedSDP.XTailError

/-!
# A rational basis with uniformly bounded entries

The inverse pivot coordinates are only needed on the recorded tail.
On the enlarged parameter set, bound the rational basis entrywise. This
is sufficient for uniform transfer even off the positive definite locus.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix MvPolynomial Contact Scales

variable {n m e N s i a : ℕ} {k : XShape n m}

structure XBasis (n e : ℕ) where
  F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ)
  q : MvPolynomial (Fin e) ℝ
  hF : ∀ i j, (F i j).totalDegree ≤ n ^ 3
  hq : q.totalDegree ≤ n ^ 3

namespace XBasis
variable (D : XBasis n e)

def mat (θ : Fin e → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => eval θ (D.F i j) / eval θ D.q

def lift (θ : Fin e → ℝ) (x : XOrd n a → ℝ) :=
  D.mat θ * gBlock x * (D.mat θ)ᵀ

def guards (h : ℝ) : Option (Fin n × Fin n) → MvPolynomial (Fin e) ℝ
  | none => C 1 - (C h * D.q)^2
  | some p => (D.F p.1 p.2)^2 - (C (2^n) * D.q)^2

abbrev Params (k : XShape n m) (N s : ℕ) (h : ℝ) (i : ℕ) :=
  BoxParam (D.guards h) h (k.gSide N s i)

theorem guards_of {θ : Fin e → ℝ} {h : ℝ} (hd : eval θ D.q ≠ 0)
    (hb : ∀ i j, |D.mat θ i j| ≤ (2 : ℝ) ^ n) (hh : |eval θ D.q|⁻¹ ≤ h) :
    ∀ j, eval θ (D.guards h j) ≤ 0 := by
  have hp := abs_pos.mpr hd
  rintro (_|⟨a,j⟩)
  · simp only [guards,map_sub,map_pow,map_mul,eval_C,sub_nonpos]
    rw [← one_div] at hh
    have hq := one_le_pow₀ (n := 2) ((div_le_iff₀ hp).mp hh)
    rw [mul_pow,sq_abs,← mul_pow] at hq
    exact hq
  · simp only [guards,map_sub,map_pow,map_mul,eval_C,sub_nonpos]
    have hx := hb a j
    rw [mat,of_apply,abs_div,div_le_iff₀ hp] at hx
    have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,sq_abs,← mul_pow] at ht
    exact ht

theorem den_ne {h : ℝ} (p : D.Params k N s h i) : eval p.val.1 D.q ≠ 0 := by
  intro hz
  have hh := p.property.1 none
  norm_num [guards,hz] at hh

theorem entry {h : ℝ} (p : D.Params k N s h i) (j l : Fin n) :
    |D.mat p.val.1 j l| ≤ (2 : ℝ) ^ n := by
  have hx := p.property.1 (some (j,l))
  simp only [guards,map_sub,map_pow,map_mul,eval_C,sub_nonpos] at hx
  rw [mat,of_apply,abs_div,div_le_iff₀ (abs_pos.mpr (D.den_ne p))]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,sq_abs,← mul_pow]

theorem degree (hn : 3 ≤ n) : 2 * n ^ 3 ≤ n ^ 10 := by
  rw [show 10 = 7 + 3 by decide,pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 3 ^ 7).trans (Nat.pow_le_pow_left hn _))

theorem guards_degree (h : ℝ) (hn : 3 ≤ n) (j) :
    (D.guards h j).totalDegree ≤ n ^ 10 := by
  have hm (a : ℝ) : ((C a * D.q)^2).totalDegree ≤ n ^ 10 := by
    refine (totalDegree_pow _ _).trans (le_trans (Nat.mul_le_mul_left 2 ?_) (degree hn))
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact D.hq
  cases j with
  | none =>
    simp only [guards]
    exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) (hm h))
  | some p =>
    simp only [guards]
    exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left 2 (D.hF p.1 p.2)).trans (degree hn))) (hm _))

def cut {h : ℝ} (p : D.Params k N s h i) : D.Params k N s h (i+1) :=
  ⟨(p.val.1,restrictG (k.mono (Nat.le_succ i)) p.val.2),p.property.1,p.property.2.1,
    k.restrictG_le p.property.2.2⟩

theorem cut_bound {h : ℝ} (p : D.Params k N s h i) (hnN : n ≤ N)
    (hi : i + 1 < levels m)
    (hs : 5 ≤ s - stageNat s (depth m) (i + 1 + 1)) (j l : Fin n) :
    |D.lift (D.cut p).val.1 (D.cut p).val.2 j l - D.lift p.val.1 p.val.2 j l| ≤
      (precisionBase N ^ (s - stageNat s (depth m) (i + 1 + 1) - 5))⁻¹ := by
  let δ := gError N s m (i+1)
  have hr := zero_lt_one.trans (precisionBase_gt_one N)
  have hd : 0 ≤ δ := inv_nonneg.mpr (pow_nonneg hr.le _)
  have hb := D.entry p
  have h1 := mul_entry_le (C := (n:ℝ)) le_rfl (by positivity : (0:ℝ) ≤ 2^n) hd
    hb (k.restrictG_delta hi p.property.2.2)
  let U := D.mat p.val.1
  change |(U * gBlock (restrictG (k.mono (Nat.le_succ i)) p.val.2) * Uᵀ) j l -
    (U * gBlock p.val.2 * Uᵀ) j l| ≤ _
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (mul_entry_le (C := (n:ℝ)) le_rfl
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) hd))
    (by positivity : (0:ℝ) ≤ 2^n) h1 (V := Uᵀ) (fun a b => hb b a) j l).trans ?_
  calc
    _ = ((n:ℝ)^2 * 2^(2*n))*δ := by rw [two_mul n,pow_add]; ring
    _ ≤ precisionBase N * δ := mul_le_mul_of_nonneg_right (pivot_factor_size hnN) hd
    _ = _ := by
      unfold δ gError
      generalize stageNat s (depth m) (i + 1 + 1) = t at *
      rw [show s-t-4 = s-t-5+1 by omega, pow_succ, _root_.mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ hr.ne', one_mul]

theorem lift_eq {θ : Fin e → ℝ} {H Y : Matrix (Fin n) (Fin n) ℝ}
    {τ : Equiv.Perm (Fin n)} (P : XPivot H τ) (k : XShape n m)
    (hu : ∀ a j, k.r ≤ j.val → D.mat θ a j = P.U a j)
    (hY : Y.IsSymm) (u : ℝ) (i : ℕ) :
    D.lift θ (k.trueG i P Y u) = P.tailY Y (k.a i) := by
  rw [lift, k.trueG_eq i P u hY, XPivot.tailY]
  ext a b
  simp only [Matrix.mul_apply,transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : k.a i ≤ j.val
  · rw [hu _ _ ((k.lo i).trans hj)]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : k.a i ≤ l.val
    · rw [hu _ _ ((k.lo i).trans hl)]
    · simp [XPivot.tailG,hl]
  · simp [XPivot.tailG,hj]

end XBasis
end SmoothedSDP.Lattice
