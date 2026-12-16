import SmoothedSDP.Regular
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
open MvPolynomial Cardinal
open scoped Cardinal

/-!
# Simultaneous generic choices for a discrete family of perturbations

Choose a tuple over a countable coefficient field. Every subtuple stays
algebraically independent after separate rational shifts and nonzero
rescalings. This handles all active sets and all relaxation levels at once.
-/

noncomputable section
namespace SmoothedSDP.Roots
open Filter Topology
variable {α τ : Type} {F : Subfield ℝ}

theorem independent_family (F : Subfield ℝ) [Countable F] (α : Type) [Countable α] :
    ∃ z : α → ℝ, AlgebraicIndependent F z := by
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' F ℝ
  haveI : Infinite ι := by
    constructor
    intro h
    letI := hb.isAlgebraic
    apply (aleph0_lt_mk (α := ℝ)).not_ge
    refine (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin F (Set.range b)) ℝ).trans
      (max_le ?_ le_rfl)
    rw [← mk_congr hb.1.aevalEquiv.toEquiv]
    exact cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  exact ⟨_, hb.1.comp (Infinite.natEmbedding ι ∘ f) ((Infinite.natEmbedding ι).injective.comp hf)⟩

theorem independent_affine {z : α → ℝ} (hz : AlgebraicIndependent F z)
    (a b : α → F) (ha : ∀ i, a i ≠ 0) :
    AlgebraicIndependent F (fun i => algebraMap F ℝ (a i) * z i + algebraMap F ℝ (b i)) := by
  let f : α → MvPolynomial α F := fun i => C (a i) * X i + C (b i)
  let g : α → MvPolynomial α F := fun i => C (a i)⁻¹ * (X i - C (b i))
  have hg : (fun i => bind₁ g (f i)) = X := by
    funext i
    have hC (v : F) : bind₁ g (C v) = C v := (bind₁ g).commutes v
    simp only [f, map_add, map_mul, bind₁_X_right, hC]
    unfold g
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ha i), map_one, one_mul, sub_add_cancel]
  have hi : Function.Injective (bind₁ f) := by
    apply Function.LeftInverse.injective (g := bind₁ g)
    intro p
    rw [bind₁_bind₁, hg, bind₁_X_left]
    rfl
  rw [algebraicIndependent_iff_injective_aeval] at hz ⊢
  intro p q he
  apply hi
  apply hz
  simpa only [aeval_bind₁, f, map_add, map_mul, aeval_C, aeval_X] using he

/-- A single family of positive shifts, each strictly below one. -/
theorem generic_unit (F : Subfield ℝ) [Countable F] (α : Type) [Countable α] :
    ∃ z : α → ℝ, AlgebraicIndependent F z ∧ ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨y, hy⟩ := independent_family F α
  choose n hn using fun i => exists_nat_gt (-y i)
  choose m hm using fun i => exists_nat_gt (y i + n i)
  have hpos (i) : 0 < (m i : ℝ) := by linarith [hn i, hm i]
  have hne (i) : (m i : F) ≠ 0 := by exact_mod_cast (show m i ≠ 0 by exact_mod_cast (hpos i).ne')
  refine ⟨_, independent_affine hy (fun i => (m i : F)⁻¹)
    (fun i => (m i : F)⁻¹ * n i) (fun i => inv_ne_zero (hne i)), fun i => ?_⟩
  simp only [map_inv₀, map_mul, map_natCast, Set.mem_Ioo]
  rw [← mul_add, ← div_eq_inv_mul]
  exact ⟨div_pos (by linarith [hn i]) (hpos i), (div_lt_one (hpos i)).mpr (hm i)⟩

def relax (k : ℕ) (v : ℝ) : ℝ := v / ((k : ℝ) + 1)

@[simp] theorem relax_zero (v : ℝ) : relax 0 v = v := by simp [relax]

theorem relax_pos {v : ℝ} (hv : 0 < v) (k : ℕ) : 0 < relax k v := by
  unfold relax
  positivity

theorem relax_lt_one {v : ℝ} (hv : v < 1) (k : ℕ) : relax k v < 1 := by
  exact (div_lt_one (by positivity : 0 < (k : ℝ) + 1)).mpr (by
    linarith [Nat.cast_nonneg (α := ℝ) k])

theorem relax_tendsto (v : ℝ) : Tendsto (fun k => relax k v) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

theorem independent_relax {z : α → ℝ} (hz : AlgebraicIndependent F z)
    (e : τ ↪ α) (k : τ → ℕ) :
    AlgebraicIndependent F (fun i => relax (k i) (z (e i))) := by
  have h := independent_affine (hz.comp e e.injective)
    (fun i => ((k i : F) + 1)⁻¹) (fun _ => 0)
    (fun i => inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (k i)))
  simpa only [relax, map_inv₀, map_add, map_natCast, map_one, map_zero, add_zero,
    Function.comp_apply, div_eq_inv_mul] using h

end SmoothedSDP.Roots
