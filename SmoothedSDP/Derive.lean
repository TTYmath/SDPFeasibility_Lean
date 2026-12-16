import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Real.Basic

/-!
# Prescribing a derivation at algebraically independent coordinates

An arbitrary assignment of derivatives to the generators twists the
polynomial subalgebra's action on the dual numbers. Formal smoothness
lifts the identity through the square-zero projection. The infinitesimal
component is the desired derivation.
-/

noncomputable section
namespace SmoothedSDP.Roots
open TrivSqZeroExt MvPolynomial

private theorem smooth_extension (K : Type*) [Field K] [CharZero K] [Algebra K ℝ] :
    Algebra.FormallySmooth K ℝ := by
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' K ℝ
  have := hb.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hb.1

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smooth_subalgebra (F : Subfield ℝ) (s : Set ℝ) :
    Algebra.FormallySmooth (Algebra.adjoin F s) ℝ := by
  have : Algebra.FormallySmooth (Algebra.adjoin F s) (IntermediateField.adjoin F s) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors _)
  have := smooth_extension (IntermediateField.adjoin F s)
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin F s) _

private theorem lift_section (F : Subfield ℝ) (A : Type) [CommRing A]
    [Algebra F A] [Algebra A ℝ] [IsScalarTower F A ℝ] [Algebra.FormallySmooth A ℝ]
    (g : A →ₐ[F] DualNumber ℝ) (hg : ∀ u, fst (g u) = algebraMap A ℝ u) :
    ∃ s : ℝ →ₐ[F] DualNumber ℝ, (∀ x, fst (s x) = x) ∧
      ∀ u, s (algebraMap A ℝ u) = g u := by
  letI : Algebra A (DualNumber ℝ) := g.toRingHom.toAlgebra
  let π : DualNumber ℝ →ₐ[A] ℝ :=
    { toRingHom := (fstHom F ℝ ℝ).toRingHom
      commutes' := hg }
  have hπ : Function.Surjective π := fst_surjective
  have hnil : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℝ ℝ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℝ) π hπ hnil
  let s' : ℝ →ₐ[F] DualNumber ℝ :=
    { toRingHom := s.toRingHom
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_apply F A ℝ]
        exact (s.commutes (algebraMap F A c)).trans (g.commutes c) }
  exact ⟨s', Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℝ) π hπ hnil,
    s.commutes⟩

private def of_section (F : Subfield ℝ) (s : ℝ →ₐ[F] DualNumber ℝ)
    (hs : ∀ x, fst (s x) = x) : Derivation F ℝ ℝ where
  toFun := fun x => snd (s x)
  map_add' := fun x y => by rw [map_add, snd_add]
  map_smul' := fun c x => by rw [map_smul]; rfl
  map_one_eq_zero' := by change snd (s 1) = 0; rw [map_one]; rfl
  leibniz' := by
    intro x y
    change snd (s (x * y)) = x * snd (s y) + y * snd (s x)
    rw [map_mul, DualNumber.snd_mul, hs, hs, mul_comm (snd (s x))]

/-- Every infinitesimal motion at algebraically independent coordinates
is induced by a derivation fixing the base field. No cardinality bound on
the subfield or coordinate family is needed. -/
theorem prescribe_derivation {τ : Type*} (F : Subfield ℝ) {y : τ → ℝ}
    (hy : AlgebraicIndependent F y) (v : τ → ℝ) :
    ∃ d : Derivation F ℝ ℝ, ∀ i, d (y i) = v i := by
  let A := Algebra.adjoin F (Set.range y)
  have : Algebra.FormallySmooth A ℝ := smooth_subalgebra F (Set.range y)
  let z : τ → DualNumber ℝ := fun i => (y i, v i)
  let g : A →ₐ[F] DualNumber ℝ := (aeval z).comp hy.repr
  have hg (u : A) : fst (g u) = algebraMap A ℝ u := by
    change fstHom F ℝ ℝ (aeval z (hy.repr u)) = _
    rw [comp_aeval_apply]
    exact hy.aeval_repr u
  obtain ⟨s, hs, hu⟩ := lift_section F A g hg
  refine ⟨of_section F s hs, fun i => ?_⟩
  have he : s (y i) = z i := by
    have h := hu (hy.aevalEquiv (X i))
    change s (algebraMap (Algebra.adjoin F (Set.range y)) ℝ (hy.aevalEquiv (X i))) =
      aeval z (hy.aevalEquiv.symm (hy.aevalEquiv (X i))) at h
    rwa [hy.algebraMap_aevalEquiv, aeval_X, AlgEquiv.symm_apply_apply, aeval_X] at h
  change snd (s (y i)) = _
  rw [he]
  rfl

end SmoothedSDP.Roots
