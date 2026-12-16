import SmoothedSDP.KernelFormula
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Projection onto the kernel of a symmetric rational matrix

Above the last nonzero coefficient of the determinant, the adjugate
recurrence reduces to multiplication by −G. Its coefficients eventually
vanish. For a symmetric G the kernels of G² and G coincide, so the
selected coefficient already has image contained in the kernel.
-/

namespace SmoothedSDP.Project
open Matrix FL Finset

variable {K : Type} [Fintype K] [DecidableEq K] (G : Matrix K K ℚ)

/-- Select the unique last nonzero coefficient, including the case of a
constant determinant. The bound also covers the empty matrix. -/
theorem proj_eq : ∃ k : ℕ, coef G k ≠ 0 ∧ (∀ j, k < j → coef G j = 0) ∧
    proj G = (coef G k)⁻¹ • B G k := by
  let T := univ.filter (fun k : Fin (Fintype.card K + 1) => coef G k.val ≠ 0)
  have ht : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [coef_zero]⟩⟩
  obtain ⟨k, hk, hmax⟩ := T.exists_max_image Fin.val ht
  have hne := (mem_filter.mp hk).2
  have hlast (j : ℕ) (hj : k.val < j) : coef G j = 0 := by
    by_cases hj' : j ≤ Fintype.card K
    · by_contra h
      exact hj.not_ge (hmax ⟨j, Nat.lt_succ_of_le hj'⟩ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · have hl : (univ : Finset K).card < j := by rw [card_univ]; exact lt_of_not_ge hj'
      rw [coef, pencil, coeff_det_one_add_X_smul_eq_sum_minors,
        powersetCard_eq_empty.mpr hl, sum_empty]
  refine ⟨k.val, hne, hlast, ?_⟩
  rw [proj, sum_eq_single k]
  · exact if_pos ⟨hne, fun j hj => hlast _ hj⟩
  · intro j _ hj
    apply if_neg
    intro h
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · exact hne (h.2 k hlt)
    · exact h.1 (hlast _ hlt)
  · exact fun h => (h (mem_univ k)).elim

theorem proj_symm (h : G.IsSymm) : (proj G).IsSymm := by
  obtain ⟨k, _, _, hk⟩ := proj_eq G
  rw [hk]
  have hp : (pencil G).IsSymm := isSymm_one.add ((h.map Polynomial.C).smul _)
  exact (hp.adjugate.map (fun q => q.coeff k)).smul _

private theorem annihilate (h : G.IsSymm) (k : ℕ)
    (hlast : ∀ j, k < j → coef G j = 0) : G * B G k = 0 := by
  let deg (p : K × K) := ((pencil G).adjugate p.1 p.2).natDegree
  let d := (univ : Finset (K × K)).sup deg + 1 + k
  have hd : B G d = 0 := by
    ext i j
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hij : deg (i,j) ≤ (univ : Finset (K × K)).sup deg :=
      le_sup (f := deg) (mem_univ _)
    exact lt_of_le_of_lt hij (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ k))
  have descend (m : ℕ) (hm : m ≤ d) : k ≤ m → G * B G m = 0 := by
    induction hm using Nat.decreasingInduction with
    | self => intro _; rw [hd, Matrix.mul_zero]
    | of_succ m _ ih =>
      intro hkm
      have he := ih (hkm.trans (Nat.le_succ _))
      rw [B_succ, hlast _ (Nat.lt_succ_of_le hkm), zero_smul, zero_sub, Matrix.mul_neg,
        neg_eq_zero] at he
      apply (conjTranspose_mul_self_mul_eq_zero G (B G m)).mp
      rw [conjTranspose_eq_transpose_of_trivial, h.eq, Matrix.mul_assoc]
      exact he
  exact descend k (Nat.le_add_left _ _) le_rfl

theorem mul_proj (h : G.IsSymm) : G * proj G = 0 := by
  obtain ⟨k, _, hlast, hk⟩ := proj_eq G
  rw [hk, Matrix.mul_smul, annihilate G h k hlast, smul_zero]

private theorem cast_smul (q : ℚ) (M : Matrix K K ℚ) :
    (Rat.castHom ℝ).mapMatrix (q • M) = (q : ℝ) • (Rat.castHom ℝ).mapMatrix M :=
  Matrix.map_smul' (Rat.cast : ℚ → ℝ) q M Rat.cast_mul

private theorem B_mulVec (x : K → ℝ) (hx : G.map (Rat.cast : ℚ → ℝ) *ᵥ x = 0) (k : ℕ) :
    (Rat.castHom ℝ).mapMatrix (B G k) *ᵥ x = (coef G k : ℝ) • x := by
  change (Rat.castHom ℝ).mapMatrix G *ᵥ x = 0 at hx
  induction k with
  | zero => rw [B_zero, map_one, one_mulVec, coef_zero, Rat.cast_one, one_smul]
  | succ k ih =>
    rw [B_succ, map_sub, cast_smul, map_one, map_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      one_mulVec, ← mulVec_mulVec, ih, Matrix.mulVec_smul, hx, smul_zero, sub_zero]

theorem proj_fix (x : K → ℝ) (hx : G.map (Rat.cast : ℚ → ℝ) *ᵥ x = 0) :
    (proj G).map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
  obtain ⟨k, hne, _, hk⟩ := proj_eq G
  change (Rat.castHom ℝ).mapMatrix (proj G) *ᵥ x = x
  rw [hk, cast_smul, Matrix.smul_mulVec, B_mulVec G x hx, Rat.cast_inv,
    inv_smul_smul₀ (by exact_mod_cast hne : (coef G k : ℝ) ≠ 0)]

end SmoothedSDP.Project
