import SmoothedSDP.BoxFamily
import SmoothedSDP.ErrorBox
import SmoothedSDP.ColumnCondition

/-!
# Common polynomial coefficients for all reverse tests of one minor

Only the chosen subspace coordinates enter the polynomials. The free
variables enter linearly. We use a closed enlargement of the admissible
domain that keeps the common denominator away from zero and bounds the
entries multiplying the errors.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix MvPolynomial Finset Scales

variable {n m N s e i ℓ : ℕ} {k : BandShape n m}

abbrev Coef (e : ℕ) := MvPolynomial (Fin e) ℝ
abbrev ColSample (m ℓ : ℕ) := Fin m → Fin (secondWidth (2 ^ ℓ))

structure ColumnModel (k : BandShape n m) (e : ℕ) where
  den : Coef e
  vec : Positions k → Fin m → Coef e
  scalar : Positions k → Coef e
  err : Positions k → Positions k → Coef e
  den_deg : den.totalDegree ≤ 2 * n ^ 5
  vec_deg : ∀ a j, (vec a j).totalDegree ≤ 2 * n ^ 5
  scalar_deg : ∀ a, (scalar a).totalDegree ≤ 2 * n ^ 5
  err_deg : ∀ a j, (err a j).totalDegree ≤ 2 * n ^ 5

theorem positions_le (k : BandShape n m) : Fintype.card (Positions k) ≤ n ^ 2 := by
  rw [card_Core (k.bounded _), coreSize, sq]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left n (k.bounded _))

namespace ColumnModel
variable (M : ColumnModel k e) (N s : ℕ) (h : ℝ)

/-- The multipliers of the nuisance variables agree with the inverse
minor at actual observations. They are defined throughout the larger box. -/
def invMat (θ : Fin e → ℝ) : Matrix (Positions k) (Positions k) ℝ :=
  Matrix.of fun a j => eval θ (M.err a j) / eval θ M.den

def offset (θ : Fin e → ℝ) (x : Fin m → ℝ) (t : ℝ) (a : Positions k) : ℝ :=
  ((∑ j, eval θ (M.vec a j) * x j) + eval θ (M.scalar a) * t) / eval θ M.den

def value (θ : Fin e → ℝ) (x : Fin m → ℝ) (t : ℝ) (η : Positions k → ℝ)
    (a : Positions k) (z : ColSample m ℓ) :=
  (∑ j, ((z j).val : ℝ) * x j) + M.offset θ x t a - (M.invMat θ *ᵥ η) a

def guards : Option (Positions k × Positions k) → Coef e
  | none => C 1 - (C h * M.den) ^ 2
  | some p => (M.err p.1 p.2) ^ 2 - (C (precisionBase N) * M.den) ^ 2

abbrev Params (i : ℕ) := BoxParam (M.guards N h) h (ordBound k N s i)

def row (a : Positions k) (p : M.Params N s h i) (z : ColSample m ℓ) : ℝ :=
  M.value p.val.1 (ordX p.val.2) (ordT p.val.2) (ordErr p.val.2) a z

def numerator (i : ℕ) (a : Positions k) (z : ColSample m ℓ) : OrdinaryVars k i → Coef e :=
  Sum.elim (fun j => C ((z j).val : ℝ) * M.den + M.vec a j)
    (Sum.elim (fun _ => M.scalar a) (fun p => -M.err a p.val))

theorem row_eq (a : Positions k) (p : M.Params N s h i) (z : ColSample m ℓ) :
    M.row N s h a p z =
      (∑ j, eval p.val.1 (M.numerator i a z j) * p.val.2 j) / eval p.val.1 M.den := by
  have hd := p.property.1 none
  simp only [guards, map_sub, map_pow, map_mul, eval_C, sub_nonpos] at hd
  have hne : eval p.val.1 M.den ≠ 0 := by intro hx; norm_num [hx] at hd
  unfold row value offset
  rw [Matrix.mulVec, dotProduct, ordErr_sum]
  simp only [Fintype.sum_sum_type, numerator, Sum.elim_inl, Sum.elim_inr, map_add, map_mul,
    map_neg, eval_C, add_mul, sum_add_distrib, Fintype.sum_unique, neg_mul, sum_neg_distrib,
    invMat, Matrix.of_apply, div_mul_eq_mul_div, ← sum_div]
  unfold ordX ordT
  simp only [mul_right_comm _ (eval p.val.1 M.den) _, ← sum_mul]
  field_simp
  ring

theorem guards_of {θ : Fin e → ℝ} (hd : eval θ M.den ≠ 0)
    (hb : ∀ a j, |M.invMat θ a j| ≤ precisionBase N) (hh : |eval θ M.den|⁻¹ ≤ h) :
    ∀ j, eval θ (M.guards N h j) ≤ 0 := by
  have hp := abs_pos.mpr hd
  rintro (_ | ⟨a,j⟩)
  · simp only [guards, map_sub, map_pow, map_mul, eval_C, sub_nonpos]
    have ht : 1 ≤ h * |eval θ M.den| := by
      rw [← one_div] at hh
      exact (div_le_iff₀ hp).mp hh
    have hq := one_le_pow₀ (n := 2) ht
    rw [mul_pow,sq_abs,← mul_pow] at hq
    exact hq
  · simp only [guards, map_sub, map_pow, map_mul, eval_C, sub_nonpos]
    have hx := hb a j
    rw [invMat, Matrix.of_apply,abs_div,div_le_iff₀ hp] at hx
    have hq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,sq_abs,← mul_pow] at hq
    exact hq

theorem den_ne (p : M.Params N s h i) : eval p.val.1 M.den ≠ 0 := by
  have hd := p.property.1 none
  intro hx
  norm_num [guards,hx] at hd

theorem entry_le (p : M.Params N s h i) (a j : Positions k) :
    |M.invMat p.val.1 a j| ≤ precisionBase N := by
  have hx := p.property.1 (some (a,j))
  simp only [guards,map_sub,map_pow,map_mul,eval_C,sub_nonpos] at hx
  rw [invMat,Matrix.of_apply,abs_div,div_le_iff₀ (abs_pos.mpr (M.den_ne N s h p))]
  have hr := zero_lt_one.trans (precisionBase_gt_one N)
  apply abs_le_of_sq_le_sq _ (mul_nonneg hr.le (abs_nonneg _))
  rwa [mul_pow,sq_abs,← mul_pow]

theorem guards_degree (hn : 3 ≤ n) (j) :
    (M.guards N h j).totalDegree ≤ n ^ 8 := by
  have hu : 2 * (2 * n ^ 5) ≤ n ^ 8 := by
    rw [show 8 = 3 + 5 by decide, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((by decide : 2 * 2 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn _))
  have hm (a : ℝ) : ((C a * M.den) ^ 2).totalDegree ≤ n ^ 8 := by
    refine (totalDegree_pow _ _).trans (le_trans (Nat.mul_le_mul_left 2 ?_) hu)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact M.den_deg
  cases j with
  | none =>
    simp only [guards]
    exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) (hm h))
  | some p =>
    simp only [guards]
    exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left 2 (M.err_deg p.1 p.2)).trans hu)) (hm _))

theorem num_degree (i : ℕ) (a : Positions k) (z : ColSample m ℓ) (j) :
    (M.numerator i a z j).totalDegree ≤ 2 * n ^ 5 := by
  rcases j with j | (_ | p)
  · simp only [numerator, Sum.elim_inl]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (M.vec_deg _ _))
    rw [totalDegree_C, zero_add]
    exact M.den_deg
  · exact M.scalar_deg a
  · simp only [numerator, Sum.elim_inr,totalDegree_neg]
    exact M.err_deg a p.val

end ColumnModel
end SmoothedSDP.Lattice
