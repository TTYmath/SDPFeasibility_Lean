import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Determinant contraction of an ellipsoid update

The matrix determinant lemma gives monotonicity by successive positive
rank-one additions. Applied to a single negative rank-one correction, it
also measures the decrease left after a small uniform dilation.
-/

namespace SmoothedSDP.Ellipsoid
open Matrix Finset

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℝ}

private theorem rank_det (ha : A.PosDef) (w : K → ℝ) (t : ℝ) :
    (A + t • vecMulVec w w).det = A.det * (1 + t * (w ⬝ᵥ (A⁻¹ *ᵥ w))) := by
  have he : A + t • vecMulVec w w = A * (1 + vecMulVec (t • (A⁻¹ *ᵥ w)) w) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_smul, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha.isUnit), one_mulVec,
      smul_vecMulVec]
  rw [he, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul]

private theorem rank_add (ha : A.PosDef) (w : K → ℝ) :
    A.det ≤ (A + vecMulVec w w).det := by
  have h := rank_det ha w 1
  rw [one_smul, one_mul] at h
  rw [h]
  apply le_mul_of_one_le_right ha.det_pos.le
  apply le_add_of_nonneg_right
  simpa only [star_trivial] using ha.inv.posSemidef.dotProduct_mulVec_nonneg w

omit [Fintype K] [DecidableEq K] in
private theorem rank_psd [Finite K] (w : K → ℝ) : (vecMulVec w w).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star w

/-- Determinants increase with the quadratic form above a positive
definite matrix. -/
theorem det_mono (ha : A.PosDef) (hb : B.IsSymm)
    (h : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : A.det ≤ B.det := by
  have hp : (B - A).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_iff_isSymm.mpr hb).sub ha.isHermitian)
    intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub]
    exact sub_nonneg.mpr (h x)
  obtain ⟨n, v, he⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hp
  simp only [star_trivial] at he
  have hs (s : Finset (Fin n)) :
      let M := A + ∑ i ∈ s, vecMulVec (v i) (v i)
      M.PosDef ∧ A.det ≤ M.det := by
    induction s using Finset.induction_on with
    | empty => simpa using ha
    | @insert i s hi ih =>
      dsimp only
      rw [sum_insert hi, add_comm (vecMulVec (v i) (v i)), ← add_assoc]
      exact ⟨ih.1.add_posSemidef (rank_psd (v i)), ih.2.trans (rank_add ih.1 (v i))⟩
  have hB : B = A + ∑ i, vecMulVec (v i) (v i) := by rw [← he, add_sub_cancel]
  rw [hB]
  exact (hs univ).2

private theorem dilation {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1 + u) ^ n * (1 - n * u) ≤ 1 := by
  have he : 1 - n * u ≤ (1 - u) ^ n := by
    simpa only [mul_neg, ← sub_eq_add_neg] using one_add_mul_le_pow
      (show -2 ≤ -u by linarith) n
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1 + u) ^ n)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hu')) (by nlinarith)

private theorem scalar_contract {n : ℕ} (hn : 0 < n) {η q : ℝ}
    (hd : η = 1 / (1024 * (n : ℝ))) (hq : 1 / 16 ≤ q) :
    (1 + 8 * η ^ 2) ^ n * (1 + (-η / (1 + 8 * η ^ 2)) * q) ≤ 1 - η / 32 := by
  have hm : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < η := by rw [hd]; positivity
  have hs : η ≤ 1 / 1024 := by
    rw [hd]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hu : 8 * η ^ 2 ≤ 1 / 2 := by nlinarith [mul_self_le_mul_self hp.le hs]
  have he : n * (8 * η ^ 2) = η / 128 := by
    rw [hd]
    field_simp
    ring
  have hg := dilation (n := n) (u := 8 * η ^ 2) (by positivity) (by linarith)
  rw [he] at hg
  have hq' : η / 24 ≤ η * q / (1 + 8 * η ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 + 8 * η ^ 2 ≤ 3 / 2)
      (by positivity : 0 ≤ η / 24)).trans (by nlinarith)
  have hc : 1 + (-η / (1 + 8 * η ^ 2)) * q ≤ (1 - η / 128) * (1 - η / 32) := by
    rw [neg_div, neg_mul, div_mul_eq_mul_div]
    nlinarith [sq_nonneg η]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1 + 8 * η ^ 2) ^ n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by linarith) hg


omit [DecidableEq K] in
private theorem rank_form (w x : K → ℝ) :
    x ⬝ᵥ (vecMulVec w w *ᵥ x) = (x ⬝ᵥ w)^2 := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w x, pow_two]

/-- The negative rank-one term dominates the uniform dilation, including
the slack allowed for rounding. -/
theorem contract [Nonempty K] {v : K → ℝ} {η : ℝ}
    (ha : A.PosDef) (hb : B.PosDef)
    (hn : η = 1 / (1024 * (Fintype.card K : ℝ)))
    (hs : 1 / 16 ≤ v ⬝ᵥ (A *ᵥ v))
    (h : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤
      (1 + 8 * η ^ 2) * (x ⬝ᵥ (A *ᵥ x)) - η * (x ⬝ᵥ (A *ᵥ v)) ^ 2) :
    B.det ≤ (1 - η / 32) * A.det := by
  let a := 1 + 8 * η ^ 2
  let w := A *ᵥ v
  let U := a • A - η • vecMulVec w w
  have hsU : U.IsSymm :=
    ((isHermitian_iff_isSymm.mp ha.isHermitian).smul a).sub
      ((isHermitian_iff_isSymm.mp (rank_psd w).isHermitian).smul η)
  have hu : B.det ≤ U.det := by
    refine det_mono hb hsU fun x => ?_
    unfold U
    rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, rank_form]
    exact h x
  have hp : a ≠ 0 := by unfold a; positivity
  have he : U = a • (A + (-η / a) • vecMulVec w w) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hp, neg_smul, ← sub_eq_add_neg]
  have hv : A⁻¹ *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha.isUnit),
      one_mulVec]
  refine hu.trans ?_
  rw [he, det_smul, rank_det ha, hv, dotProduct_comm w v, mul_comm A.det, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar_contract Fintype.card_pos hn hs) ha.det_pos.le

end SmoothedSDP.Ellipsoid
