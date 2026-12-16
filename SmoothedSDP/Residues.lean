import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Integer points in the image of a box

For an integral nonsingular square matrix A, pick one representative of
each coset of Aℤʲ in ℤʲ. Taking fractional parts in inverse coordinates
puts all representatives in A[0,1)ʲ. Translating by A times the possible
digit vectors gives distinct integer points in A[0,t)ʲ.
-/

namespace SmoothedSDP.Lattice
open Matrix

variable {j : ℕ} (A : Matrix (Fin j) (Fin j) ℤ)

/-- The index of the column lattice is the absolute determinant. -/
theorem quotient_card (hA : A.det ≠ 0) :
    Nat.card ((Fin j → ℤ) ⧸ A.toLin'.range) = A.det.natAbs := by
  have hinj : Function.Injective A.toLin' :=
    mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero hA)
  let e := LinearEquiv.ofInjective A.toLin' hinj
  rw [← Submodule.natAbs_det_equiv A.toLin'.range e, ← LinearMap.det_toLin' A]
  rfl

private theorem cast_mulVec_eq (v : Fin j → ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (v i : ℝ)) =
      (fun i => ((A.mulVec v) i : ℝ)) := by
  funext i
  exact ((Int.castRingHom ℝ).map_mulVec A v i).symm

private theorem quotient_mulVec (v : Fin j → ℤ) :
    A.toLin'.range.mkQ (A.mulVec v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩

/-- Each coset contains an integer point whose inverse coordinates
belong to the half-open unit cube. -/
theorem unit_representatives (hA : A.det ≠ 0) :
    ∃ g : Fin A.det.natAbs → (Fin j → ℤ), Function.Injective (A.toLin'.range.mkQ ∘ g) ∧
      ∀ a, ∃ u : Fin j → ℝ,
        (A.map (Int.cast : ℤ → ℝ)).mulVec u = (fun i => (g a i : ℝ)) ∧
        ∀ i, 0 ≤ u i ∧ u i < 1 := by
  let N := A.toLin'.range
  have hcard := quotient_card A hA
  letI := Nat.finite_of_card_ne_zero (hcard.trans_ne (Int.natAbs_ne_zero.mpr hA))
  letI := Fintype.ofFinite ((Fin j → ℤ) ⧸ N)
  let e : Fin A.det.natAbs ≃ ((Fin j → ℤ) ⧸ N) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)).symm
  choose z hz using fun a => N.mkQ_surjective (e a)
  let B := A.map (Int.cast : ℤ → ℝ)
  have hB : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    exact (Int.cast_det (R := ℝ) A).symm.trans_ne (Int.cast_ne_zero.mpr hA)
  let x := fun a => B⁻¹.mulVec (fun i => (z a i : ℝ))
  let k := fun a i => ⌊x a i⌋
  let g := fun a => z a - A.mulVec (k a)
  have he (a) : N.mkQ (g a) = e a := by
    unfold g
    rw [map_sub, hz, quotient_mulVec, sub_zero]
  refine ⟨g, ?_, ?_⟩
  · change Function.Injective (N.mkQ ∘ g)
    rw [show N.mkQ ∘ g = ⇑e from funext he]
    exact e.injective
  · intro a
    refine ⟨fun i => Int.fract (x a i), ?_, fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
    change B.mulVec (x a - (fun i => (k a i : ℝ))) = _
    have hx : B.mulVec (x a) = (fun i => (z a i : ℝ)) := by
      unfold x
      rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
    rw [mulVec_sub, hx, cast_mulVec_eq]
    funext i
    simp only [g, Pi.sub_apply, Int.cast_sub]



/-- The translates indexed by a coset and a vector of digits are all
distinct. Each inverse coordinate lies in [0,t). -/
theorem residues_box (hA : A.det ≠ 0) (t : ℕ) :
    ∃ f : (Fin A.det.natAbs × (Fin j → Fin t)) → (Fin j → ℤ), Function.Injective f ∧
      ∀ a, ∃ u : Fin j → ℝ,
        (A.map (Int.cast : ℤ → ℝ)).mulVec u = (fun i => (f a i : ℝ)) ∧
        ∀ i, 0 ≤ u i ∧ u i < (t : ℝ) := by
  obtain ⟨g, hg, hv⟩ := unit_representatives A hA
  let digit := fun (d : Fin j → Fin t) i => ((d i).val : ℤ)
  let f := fun a : Fin A.det.natAbs × (Fin j → Fin t) => g a.1 + A.mulVec (digit a.2)
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨b, d'⟩ he
    change g a + A.mulVec (digit d) = g b + A.mulVec (digit d') at he
    have hq := congrArg A.toLin'.range.mkQ he
    rw [map_add, map_add, quotient_mulVec, quotient_mulVec, add_zero, add_zero] at hq
    have hab : a = b := hg hq
    subst b
    have hinj : Function.Injective A.mulVec :=
      mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero hA)
    have hd : digit d = digit d' := hinj (add_left_cancel he)
    have heq : d = d' := funext fun i => Fin.ext (Int.natCast_inj.mp (congrFun hd i))
    rw [heq]
  · rintro ⟨a, d⟩
    obtain ⟨v, hAv, hbox⟩ := hv a
    refine ⟨v + (fun i => (digit d i : ℝ)), ?_, ?_⟩
    · rw [mulVec_add, hAv, cast_mulVec_eq]
      funext i
      simp only [f, Pi.add_apply, Int.cast_add]
    · intro i
      simp only [digit, Pi.add_apply, Int.cast_natCast]
      have hi : ((d i).val : ℝ) + 1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt (d i).isLt
      exact ⟨add_nonneg (hbox i).1 (Nat.cast_nonneg _), by linarith only [hi, (hbox i).2]⟩

/-- A symmetric bound convenient for use in the interval estimate. -/
theorem residues (hA : A.det ≠ 0) (t : ℕ) :
    ∃ f : (Fin A.det.natAbs × (Fin j → Fin t)) → (Fin j → ℤ), Function.Injective f ∧
      ∀ a, ∃ u : Fin j → ℝ,
        (A.map (Int.cast : ℤ → ℝ)).mulVec u = (fun i => (f a i : ℝ)) ∧
        ∀ i, |u i| ≤ (t : ℝ) + 1 := by
  obtain ⟨f, hf, h⟩ := residues_box A hA t
  refine ⟨f, hf, fun a => ?_⟩
  obtain ⟨u, hu, hb⟩ := h a
  refine ⟨u, hu, fun i => ?_⟩
  rw [abs_of_nonneg (hb i).1]
  exact (hb i).2.le.trans (le_add_of_nonneg_right zero_le_one)

end SmoothedSDP.Lattice

