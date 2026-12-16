import SmoothedSDP.VectorStar
import SmoothedSDP.VectorFactor
import SmoothedSDP.XRates
import SmoothedSDP.PivotPatterns

/-!
# A rational quadratic family for the first vector test

Only the pencil coefficients and the homogeneous scalar enter the
determinant. The ordinary coordinates are the retained factor entries.
A common finite box and determinant guard can be chosen after conditioning.
-/

noncomputable section
namespace SmoothedSDP.Lattice.VTest
open Finset Matrix MvPolynomial Multi Scales

variable {n m e H N s i : ℕ} {k : XShape n m}

abbrev Digit (m H : ℕ) := Fin m → Fin (H + 2 * ⌈Real.sqrt H⌉₊)

def pos (k : XShape n m) (a : Fin k.H) := (Fintype.equivFin (Trail n k.r)).symm a

def fst (k : XShape n m) (a : Fin k.H) := k.σ (pos k a).val.1
def snd (k : XShape n m) (a : Fin k.H) := k.σ (pos k a).val.2

/-- The fixed pencil G includes the background digits c. The current
row z replaces c at exactly the position being tested. -/
structure Model (k : XShape n m) (e : ℕ) where
  Q : Matrix (Fin e) (Fin m) ℤ
  G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (e + 1)) ℝ)
  deg : ∀ a b, (G a b).totalDegree ≤ 1
  c : Fin k.H → Fin m → ℝ

namespace Model
variable (M : Model k e) (N s H : ℕ) (h : ℝ)

def D := M.G.submatrix (lead k) (lead k)
def den := M.D.det
def guard (_ : Unit) := C 1 - (C h * M.den) ^ 2

abbrev Params (i : ℕ) := BoxParam (M.guard h) h (bound k N s i)

def offset (θ : Fin (e + 1) → ℝ) (y : Kept k i → ℝ) (a : Fin k.H) : ℝ :=
  let T := M.G.map (eval θ)
  (∑ j, M.c a j * vectorX M.Q θ j) - T (fst k a) (snd k a) +
    pivotEntry T (lead k) (fst k a) (snd k a) + gram y (pos k a).val.1 (pos k a).val.2

def test (i : ℕ) (p : M.Params N s h i) (a : Fin k.H) (z : Digit m H) :=
  (∑ j, ((z j).val : ℝ) * vectorX M.Q p.val.1 j) - M.offset p.val.1 p.val.2 a

def observed (a : Fin k.H) (z : Digit m H) :=
  M.G (fst k a) (snd k a) + ∑ j, C (((z j).val : ℝ) - M.c a j) * vectorXPoly M.Q j

def num (a : Fin k.H) (z : Digit m H) :=
  pivotNumerator M.D (fun j => M.G (lead k j) (fst k a))
    (fun j => M.G (lead k j) (snd k a)) (M.observed H a z) 1

theorem eval_den (θ : Fin (e + 1) → ℝ) :
    eval θ M.den = ((M.G.map (eval θ)).submatrix (lead k) (lead k)).det :=
  (eval θ).map_det M.D

theorem guard_of {θ : Fin (e + 1) → ℝ} (hd : eval θ M.den ≠ 0)
    (hb : |eval θ M.den|⁻¹ ≤ h) (j) : eval θ (M.guard h j) ≤ 0 := by
  simp only [guard, map_sub, map_pow, map_mul, eval_C, sub_nonpos]
  have ht : 1 ≤ h * |eval θ M.den| := by
    rw [← one_div] at hb
    exact (div_le_iff₀ (abs_pos.mpr hd)).mp hb
  have hq := one_le_pow₀ (n := 2) ht
  rw [mul_pow,sq_abs,← mul_pow] at hq
  exact hq

theorem den_ne (p : M.Params N s h i) : eval p.val.1 M.den ≠ 0 := by
  have hd := p.property.1 ()
  intro hx
  norm_num [guard, hx] at hd

theorem den_degree : M.den.totalDegree ≤ k.r :=
  det_affine_degree M.D fun j l => M.deg (lead k j) (lead k l)

theorem guard_degree (j : Unit) : (M.guard h j).totalDegree ≤ 2 * k.r := by
  unfold guard
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega)
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ?_)))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact M.den_degree

theorem num_degree (a : Fin k.H) (z : Digit m H) :
    (M.num H a z).totalDegree ≤ k.r + 1 := by
  refine pivotNumerator_degree _ _ _ _ _ (fun _ _ => M.deg _ _) (fun _ => M.deg _ _)
    (fun _ => M.deg _ _) ?_
  unfold observed
  refine (totalDegree_add _ _).trans (max_le (M.deg _ _) ?_)
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact vectorXPoly_degree M.Q _

theorem eval_num (p : M.Params N s h i) (a : Fin k.H) (z : Digit m H) :
    M.test N s H h i p a z = eval p.val.1 (M.num H a z) / eval p.val.1 M.den -
      ∑ l, boxEntry p.val.2 (slot k i (pos k a).val.1 l) *
        boxEntry p.val.2 (slot k i (pos k a).val.2 l) := by
  have hd : (M.D.map (eval p.val.1)).det ≠ 0 := by
    have hh := M.den_ne N s h p
    rw [M.eval_den] at hh
    exact hh
  rw [num, den, eval_pivotNumerator _ _ _ _ _ _ hd, one_mul]
  have ho : eval p.val.1 (M.observed H a z) =
      eval p.val.1 (M.G (fst k a) (snd k a)) +
      ((∑ j, ((z j).val : ℝ) * vectorX M.Q p.val.1 j) -
       (∑ j, M.c a j * vectorX M.Q p.val.1 j)) := by
    simp only [observed, map_add, map_sum, map_mul, eval_C, eval_vectorXPoly, sub_mul,
      sum_sub_distrib]
  rw [ho]
  let T := M.G.map (eval p.val.1)
  change _ - (_ - T _ _ + pivotEntry T (lead k) (fst k a) (snd k a) + gram p.val.2 _ _) =
    T (fst k a) (snd k a) + (_ - _) - pivotEntry T (lead k) (fst k a) (snd k a) -
      gram p.val.2 (pos k a).val.1 (pos k a).val.2
  ring

theorem describe (hn : 3 ≤ n) (hmn : m ≤ n ^ 2) (hd : k.dV e i < k.H) :
    Description (uniformRows k.H (Digit m H)) (M.test N s H h i) (k.dV e i)
      n (levels m) 10 (e + 1) := by
  have hr := (k.lo 0).trans (k.hi 0)
  have hs' : k.H ≤ 3 * n ^ 2 := k.small.trans (Nat.mul_le_mul_left _ hmn)
  have hl : 7 * n ^ 2 ≤ n ^ 10 := by
    rw [show 10 = 8 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 7 ≤ 3 ^ 8).trans (Nat.pow_le_pow_left hn _))
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hcnt : Fintype.card Unit + 2 * (e + 1) ≤ n ^ 10 := by
    rw [Fintype.card_unit]
    unfold XShape.dV at hd
    omega
  exact box_quadratic _ _ _ _ _ M.den (M.num H)
    (fun a => slot k i (pos k a).val.1) (fun a => slot k i (pos k a).val.2)
    (kept_card k e i) hd (levels_pos m) (by decide) hcnt
    (fun j => (M.guard_degree h j).trans (by omega))
    (M.den_degree.trans (by omega)) (fun a z => (M.num_degree H a z).trans (by omega))
    (M.den_ne N s h) (M.eval_num N s H h)

theorem move {W : ℝ} (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hs : n ^ 100 ≤ s) (hw : 1 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N)
    (hi : 1 ≤ i) (hiL : i + 1 ≤ levels m) (q : M.Params N s h (i + 1)) :
    ∃ q' : M.Params N s h i, ∀ j z, |M.test N s H h i q' j z - M.test N s H h (i + 1) q j z| ≤
      (W ^ (100 * n ^ 4))⁻¹ * xFirstRadius N s m i := by
  refine ⟨⟨(q.val.1, truncate q.val.2), q.property.1, q.property.2.1,
    truncate_bound q.property.2.2⟩, ?_⟩
  intro j z
  have hi' : i ≤ levels m := by omega
  simp only [test, offset, sub_sub_sub_cancel_left, add_sub_add_left_eq_sub]
  exact (truncate_gram q.property.2.2 hi hi' _ _).trans (transfer hn hm hmn hnN hs hw hwN hi hi')

end Model
end SmoothedSDP.Lattice.VTest
