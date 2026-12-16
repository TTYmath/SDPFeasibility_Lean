import SmoothedSDP.HighRoundEval
import Mathlib.Algebra.Order.Round

/-!
# Integer translations in prescribed column and row spaces

Expand the three outer products using the same spanning families.
Rounding the resulting coefficients once preserves both subspaces.
No independence of the families is needed.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix Finset
open scoped RealInnerProductSpace

variable {p d r s : ℕ}

/-- Integer combination of the prescribed outer products. -/
private def combine (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    (z : Fin r → Fin s → ℤ) : Matrix (Fin p) (Fin d) ℤ :=
  Matrix.of fun a b => ∑ i, ∑ j, z i j * v i a * w j b

private theorem combine_col (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    (z : Fin r → Fin s → ℤ) (b : Fin d) :
    eu ((combine v w z).col b) =
      ∑ i, ∑ j, ((z i j : ℝ) * w j b) • eu (v i) := by
  ext a
  simp only [eu_apply, col_apply, combine, of_apply, Int.cast_sum, Int.cast_mul,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

private theorem combine_row (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    (z : Fin r → Fin s → ℤ) (a : Fin p) :
    eu ((combine v w z).row a) =
      ∑ i, ∑ j, ((z i j : ℝ) * v i a) • eu (w j) := by
  ext b
  simp only [eu_apply, row_apply, combine, of_apply, Int.cast_sum, Int.cast_mul,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

private theorem combine_eval (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    (z : Fin r → Fin s → ℤ) (x : E p) (y : E d) :
    matrixEval (combine v w z) x y =
      ∑ i, ∑ j, (z i j : ℝ) * ⟪x, eu (v i)⟫ * ⟪y, eu (w j)⟫ := by
  rw [matrixEval_cols]
  simp only [combine_col, inner_sum, inner_smul_right, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hy : ⟪y, eu (w j)⟫ = ∑ b, y b * (w j b : ℝ) := by
    simp only [PiLp.inner_apply, Real.inner_apply, eu_apply]
  rw [hy, mul_sum]
  exact sum_congr rfl fun b _ => by ring

private def outer (x : E p) (y : E d) : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ :=
  ((innerₗ (E p)).flip x).smulRight ((innerₗ (E d)).flip y)

private theorem outer_apply (c : E p) (f : E d) (x : E p) (y : E d) :
    outer c f x y = ⟪x, c⟫ * ⟪y, f⟫ := rfl

private def ideal (H : ℝ) (e c : E p) (f g : E d) (t : ℝ) :=
  H ^ 90 • (outer c f - outer e g) + t • outer e f

private theorem ideal_apply (H : ℝ) (e c : E p) (f g : E d) (t : ℝ) (x : E p) (y : E d) :
    ideal H e c f g t x y =
      H ^ 90 * (⟪x, c⟫ * ⟪y, f⟫ - ⟪x, e⟫ * ⟪y, g⟫) + t * ⟪x, e⟫ * ⟪y, f⟫ := by
  simp only [ideal, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    outer_apply, smul_eq_mul, mul_assoc]

private theorem ideal_expand (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    (H t : ℝ) (e c : E p) (f g : E d)
    (he : e ∈ Submodule.span ℝ (Set.range (eu ∘ v)))
    (hc : c ∈ Submodule.span ℝ (Set.range (eu ∘ v)))
    (hf : f ∈ Submodule.span ℝ (Set.range (eu ∘ w)))
    (hg : g ∈ Submodule.span ℝ (Set.range (eu ∘ w))) :
    ∃ z : Fin r → Fin s → ℝ, ∀ x y, ideal H e c f g t x y =
      ∑ i, ∑ j, z i j * ⟪x, eu (v i)⟫ * ⟪y, eu (w j)⟫ := by
  obtain ⟨e', h₁⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp he
  obtain ⟨c', h₂⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hc
  obtain ⟨f', h₃⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  obtain ⟨g', h₄⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
  refine ⟨fun i j => H ^ 90 * (c' i * f' j - e' i * g' j) + t * e' i * f' j, fun x y => ?_⟩
  rw [ideal_apply, ← h₁, ← h₂, ← h₃, ← h₄]
  simp only [Function.comp_apply, inner_sum, inner_smul_right, sum_mul, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Rounding changes each tensor coefficient by at most one half.
The same coefficients represent the error at all pairs of arguments. -/
theorem round_in_spans (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
    (hL : Submodule.span ℝ (Set.range (eu ∘ v)) = L)
    (hK : Submodule.span ℝ (Set.range (eu ∘ w)) = K)
    (H t : ℝ) {e c : E p} {f g : E d} (he : e ∈ L) (hc : c ∈ L) (hf : f ∈ K) (hg : g ∈ K) :
    ∃ (D : Matrix (Fin p) (Fin d) ℤ) (Δ : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ),
      (∀ j, eu (D.col j) ∈ L) ∧ (∀ i, eu (D.row i) ∈ K) ∧
      (∀ x y, matrixEval D x y = pairing H e c f g t Δ x y) ∧
      ∃ z : Fin r → Fin s → ℝ, (∀ i j, |z i j| ≤ 1 / 2) ∧
        ∀ x y, Δ x y = ∑ i, ∑ j, z i j * ⟪x, eu (v i)⟫ * ⟪y, eu (w j)⟫ := by
  subst L K
  obtain ⟨z, hz⟩ := ideal_expand v w H t e c f g he hc hf hg
  let a := fun i j => round (z i j)
  let D := combine v w a
  refine ⟨D, matrixEval D - ideal H e c f g t, ?_, ?_, ?_,
    fun i j => (a i j : ℝ) - z i j, ?_, ?_⟩
  · intro j
    rw [show D = combine v w a from rfl, combine_col]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun _ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · intro i
    rw [show D = combine v w a from rfl, combine_row]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · intro x y
    simp only [pairing, LinearMap.sub_apply, ideal_apply, add_sub_cancel]
  · intro i j
    rw [abs_sub_comm]
    exact abs_sub_round (z i j)
  · intro x y
    simp only [D, LinearMap.sub_apply, combine_eval, hz, sub_mul, sum_sub_distrib]

end SmoothedSDP.Translation
