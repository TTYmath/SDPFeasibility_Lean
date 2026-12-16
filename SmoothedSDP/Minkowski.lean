import SmoothedSDP.MaxMinor
import SmoothedSDP.Sections
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Countable

/-!
# Short preimages of nonzero integer vectors

The image of a cube under a large square minor contains a nonzero integer vector
by Minkowski's convex body theorem. Cauchy–Binet supplies such a minor, and
extension by zero gives a short preimage for the rectangular matrix.
-/

open MeasureTheory Matrix Finset Equiv
namespace SmoothedSDP.Lattice
variable {p h : ℕ}

/-- A single square minor with sufficiently large determinant suffices. -/
theorem minkowski_square (B : Matrix (Fin h) (Fin h) ℝ) {t : ℝ} (ht : 0 < t)
    (hb : 1 < |B.det| * t ^ h) :
    ∃ x : Fin h → ℝ, (∀ i, |x i| ≤ t) ∧
      ∃ z : Fin h → ℤ, z ≠ 0 ∧ B.mulVec x = realVec z := by
  let b := Pi.basisFun ℝ (Fin h)
  let S := Set.Icc (fun _ : Fin h => -t) (fun _ : Fin h => t)
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [show b = Pi.basisFun ℝ (Fin h) from rfl, ZSpan.fundamentalDomain_pi_basisFun,
      Real.volume_pi_Ico (a := fun _ => 0) (b := fun _ => 1)]
    simp
  have hS : volume S = ENNReal.ofReal ((2 * t) ^ h) := by
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, ← two_mul, prod_const, card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * t)]
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin h → ℝ) <
      volume (B.toLin' '' S) := by
    have hreal : (2 : ℝ) ^ h < |B.det| * (2 * t) ^ h := by
      rw [mul_pow, mul_left_comm]
      exact lt_mul_of_one_lt_right (by positivity) hb
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', hS, hF, one_mul,
      Module.finrank_pi, Fintype.card_fin, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have hh := (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0 < (2 : ℝ)^h).trans hreal)).2 hreal
    simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using hh
  have hsymm : ∀ y ∈ B.toLin' '' S, -y ∈ B.toLin' '' S := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, ⟨fun i => neg_le_neg (hx.2 i), fun i => ?_⟩, map_neg _ _⟩
    exact neg_le.mpr (hx.1 i)
  have hconv : Convex ℝ (B.toLin' '' S) := (convex_Icc _ _).linear_image _
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨⟨v, hv⟩, hv0, x, hx, hxv⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv hvol
  have hint : ∀ i, ∃ a : ℤ, (a : ℝ) = v i := (b.mem_span_iff_repr_mem ℤ v).mp hv
  choose z hz using hint
  have heq : realVec z = v := funext hz
  refine ⟨x, fun i => abs_le.mpr ⟨hx.1 i, hx.2 i⟩, z, ?_, hxv.trans heq.symm⟩
  intro hzero
  apply hv0
  apply Subtype.ext
  change v = 0
  exact heq.symm.trans (by rw [hzero, realVec_zero])

/-- An ordered Cauchy–Binet bound, retaining the exact count of ordered minors. -/
theorem minkowski_minor (A : Matrix (Fin h) (Fin p) ℝ) {t : ℝ} (ht : 0 < t)
    (hdet : (p : ℝ) ^ h < (A * Aᵀ).det * t ^ (2 * h)) :
    ∃ e : Fin h ↪ Fin p, 1 < |(A.submatrix id e).det| * t ^ h := by
  have hd : 0 < (A * Aᵀ).det :=
    pos_of_mul_pos_left ((by positivity : 0 ≤ (p : ℝ) ^ h).trans_lt hdet) (by positivity)
  have hlarge : ∃ f : Fin h → Fin p, 1 < |(A.submatrix id f).det| * t ^ h := by
    by_contra! halt
    apply hdet.not_ge
    calc
      _ ≤ ((Fintype.card (Perm (Fin h)) : ℝ) * (A * Aᵀ).det) * t ^ (2 * h) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_mul_of_one_le_left hd.le
          (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Perm (Fin h))))
      _ = ∑ f : Fin h → Fin p, (|(A.submatrix id f).det| * t ^ h) ^ 2 := by
        rw [gram_sum_squares, sum_mul]
        refine sum_congr rfl fun f _ => ?_
        rw [mul_pow, sq_abs, ← pow_mul, Nat.mul_comm h 2]
      _ ≤ ∑ _ : Fin h → Fin p, (1 : ℝ) := by
        refine sum_le_sum fun f _ => ?_
        exact pow_le_one₀ (by positivity) (halt f)
      _ = (p : ℝ) ^ h := by simp
  obtain ⟨f, hf⟩ := hlarge
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hzero : (A.submatrix id f).det = 0 :=
      det_zero_of_column_eq hne (fun a => by simp only [submatrix_apply, hij])
    norm_num [hzero] at hf
  exact ⟨⟨f, hinj⟩, hf⟩

/-- If the Gram determinant is sufficiently large, a nonzero integer vector
has a preimage in the cube of radius `t`, hence of squared length at most `p * t²`. -/
theorem minkowski_small (hh : 0 < h) (A : Matrix (Fin h) (Fin p) ℝ) {t : ℝ}
    (ht : 0 < t) (hdet : ((p : ℝ) / t) ^ (2 * h) < (A * A.transpose).det) :
    ∃ x : Fin p → ℝ, (∑ i, (x i)^2) ≤ (p : ℝ) * t^2 ∧
      ∃ z : Fin h → ℤ, z ≠ 0 ∧ A.mulVec x = realVec z := by
  rw [div_pow, div_lt_iff₀ (by positivity)] at hdet
  have hpow : (p : ℝ) ^ h ≤ (p : ℝ) ^ (2 * h) := by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp [hh.ne']
    exact_mod_cast Nat.pow_le_pow_right hp (show h ≤ 2 * h by omega)
  obtain ⟨e, he⟩ := minkowski_minor A ht (hpow.trans_lt hdet)
  obtain ⟨y, hy, z, hz, hAy⟩ := minkowski_square (A.submatrix id e) ht he
  refine ⟨scatter e y, ?_, z, hz, (mulVec_scatter A e y).trans hAy⟩
  calc
    _ ≤ ∑ _ : Fin p, t ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (scatter_bound e y ht.le hy i) _
    _ = (p : ℝ) * t^2 := by simp

end SmoothedSDP.Lattice
