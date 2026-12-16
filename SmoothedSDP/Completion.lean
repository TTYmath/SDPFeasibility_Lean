import SmoothedSDP.Primitive
import SmoothedSDP.Sections
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Completing an integral system of rows inside a larger one

For two integer surjections whose real kernels are nested, an integral
right inverse factors the smaller system through the larger one. The new
rows are coordinates on the integral kernel of this factor map. The
change of coordinates is unimodular, so the Gram determinant is preserved.
-/

namespace SmoothedSDP.Lattice

open Matrix Module

variable {e j p : ℕ}

/-- A surjection with larger kernel descends to the smaller quotient
by an integer matrix. -/
theorem integer_factor (Q : Matrix (Fin e) (Fin p) ℤ) (B : Matrix (Fin j) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) (hB : Function.Surjective B.mulVec)
    (hker : ∀ x : Fin p → ℝ, (B.map (Int.cast : ℤ → ℝ)).mulVec x = 0 →
      (Q.map (Int.cast : ℤ → ℝ)).mulVec x = 0) :
    ∃ M : Matrix (Fin e) (Fin j) ℤ, M * B = Q ∧ Function.Surjective M.mulVec := by
  obtain ⟨R, hR⟩ := integer_right_inverse B hB
  have hZ (z : Fin p → ℤ) (hz : B *ᵥ z = 0) : Q *ᵥ z = 0 := by
    apply realVec_inj
    rw [← realVec_mul, realVec_zero]
    exact hker _ (by rw [realVec_mul, hz, realVec_zero])
  have heq : (Q * R) * B = Q := by
    apply Matrix.mulVec_injective
    funext z
    have h := hZ (R *ᵥ (B *ᵥ z) - z) (by
      rw [mulVec_sub, mulVec_mulVec _ B R, hR, one_mulVec, sub_self])
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec, mulVec_mulVec] at h
    exact h
  refine ⟨Q * R, heq, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := hQ y
  exact ⟨B *ᵥ z, by rw [mulVec_mulVec, heq, hz]⟩

/-- Complete the rows of an integral surjection to an isomorphism by
taking coordinates in the kernel, after removing a chosen lift. -/
theorem complete_surjection (M : Matrix (Fin e) (Fin j) ℤ)
    (hM : Function.Surjective M.mulVec) :
    ∃ h : ℕ, e + h = j ∧ ∃ N : Matrix (Fin h) (Fin j) ℤ,
      Function.Bijective (fromRows M N).mulVec := by
  obtain ⟨R, hR⟩ := integer_right_inverse M hM
  let K := LinearMap.ker M.mulVecLin
  let h := finrank ℤ K
  let g := (Module.finBasis ℤ K).equivFun
  let P := (LinearMap.id : (Fin j → ℤ) →ₗ[ℤ] (Fin j → ℤ)) - R.mulVecLin.comp M.mulVecLin
  have hP (z) : P z ∈ K := by
    change M *ᵥ (z - R *ᵥ (M *ᵥ z)) = 0
    rw [mulVec_sub, mulVec_mulVec _ M R, hR, one_mulVec, sub_self]
  let L := P.codRestrict K hP
  let N : Matrix (Fin h) (Fin j) ℤ := LinearMap.toMatrix' (g.toLinearMap.comp L)
  have hN (z) : N *ᵥ z = g (L z) := LinearMap.toMatrix'_mulVec _ _
  have bij : Function.Bijective (fromRows M N).mulVec := by
    constructor
    · intro x y hxy
      have hx : M *ᵥ x = M *ᵥ y := funext (fun i => congrFun hxy (.inl i))
      have hy : N *ᵥ x = N *ᵥ y := funext (fun i => congrFun hxy (.inr i))
      rw [hN, hN] at hy
      have hxy' : x - R *ᵥ (M *ᵥ x) = y - R *ᵥ (M *ᵥ y) :=
        congrArg Subtype.val (g.injective hy)
      rw [hx] at hxy'
      simpa using hxy'
    · intro y
      let a := y ∘ Sum.inl
      let b := y ∘ Sum.inr
      let z : K := g.symm b
      let x := z.val + R *ᵥ a
      have hx : M *ᵥ x = a := by
        have hz : M *ᵥ z.val = 0 := z.property
        rw [show x = _ from rfl, mulVec_add, hz, mulVec_mulVec, hR, one_mulVec, zero_add]
      have hL : L x = z := by
        apply Subtype.ext
        change x - R *ᵥ (M *ᵥ x) = z.val
        rw [hx]
        exact add_sub_cancel_right _ _
      refine ⟨x, ?_⟩
      rw [fromRows_mulVec, hx, hN, hL, show g z = b from g.apply_symm_apply b]
      funext i
      cases i <;> rfl
  refine ⟨h, ?_, N, bij⟩
  have hdim := (LinearEquiv.ofBijective (fromRows M N).mulVecLin bij).finrank_eq
  simpa only [finrank_pi, Fintype.card_sum, Fintype.card_fin] using hdim.symm

/-- Changing the row basis by an integral isomorphism preserves the Gram
determinant and the real kernel. The row index types can be different. -/
theorem change_rows {I : Type} [Fintype I] [DecidableEq I] (σ : Fin j ≃ I)
    (U : Matrix I (Fin j) ℤ) (hU : Function.Surjective U.mulVec)
    (B : Matrix (Fin j) (Fin p) ℤ) :
    ((U * B) * (U * B)ᵀ).det = (B * Bᵀ).det ∧
    ∀ x : Fin p → ℝ, ((U * B).map (Int.cast : ℤ → ℝ)).mulVec x = 0 ↔
      (B.map (Int.cast : ℤ → ℝ)).mulVec x = 0 := by
  let D := U.submatrix σ id
  have hu : IsUnit D.det := by
    apply (D.isUnit_iff_isUnit_det).mp
    apply mulVec_surjective_iff_isUnit.mp
    intro y
    obtain ⟨x, hx⟩ := hU (y ∘ σ.symm)
    refine ⟨x, funext fun i => ?_⟩
    change (U *ᵥ x) (σ i) = y i
    rw [hx, Function.comp_apply, σ.symm_apply_apply]
  constructor
  · rw [← det_submatrix_equiv_self σ]
    change ((D * B) * (D * B)ᵀ).det = (B * Bᵀ).det
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D B Bᵀ, det_mul, det_mul,
      det_transpose]
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  · have hinj : Function.Injective (D.map (Int.cast : ℤ → ℝ)).mulVec := by
      apply mulVec_injective_of_isUnit
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [← Int.cast_det]
      exact hu.map (Int.castRingHom ℝ)
    intro x
    rw [show (U * B).map (Int.cast : ℤ → ℝ) =
      U.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) from
        Matrix.map_mul (f := Int.castRingHom ℝ), ← mulVec_mulVec]
    constructor
    · intro hx
      apply hinj
      rw [mulVec_zero]
      exact funext (fun i => congrFun hx (σ i))
    · intro hx
      rw [hx, mulVec_zero]

/-- Complete Q by additional integer rows to give a basis for the
integer row lattice of B. The real kernel and squared covolume are preserved. -/
theorem completion (Q : Matrix (Fin e) (Fin p) ℤ) (B : Matrix (Fin j) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) (hB : Function.Surjective B.mulVec)
    (hker : ∀ x : Fin p → ℝ, (B.map (Int.cast : ℤ → ℝ)).mulVec x = 0 →
      (Q.map (Int.cast : ℤ → ℝ)).mulVec x = 0) :
    ∃ h : ℕ, e + h = j ∧ ∃ T : Matrix (Fin h) (Fin p) ℤ,
      let C := Matrix.fromRows Q T
      Function.Surjective C.mulVec ∧ (C * Cᵀ).det = (B * Bᵀ).det ∧
      (∀ x : Fin p → ℝ, (C.map (Int.cast : ℤ → ℝ)).mulVec x = 0 ↔
        (B.map (Int.cast : ℤ → ℝ)).mulVec x = 0) := by
  obtain ⟨M, hMB, hM⟩ := integer_factor Q B hQ hB hker
  obtain ⟨h, he, N, hU⟩ := complete_surjection M hM
  let σ : Fin j ≃ Fin e ⊕ Fin h := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, he])
  refine ⟨h, he, N * B, ?_⟩
  have hC : fromRows Q (N * B) = fromRows M N * B := by rw [fromRows_mul, hMB]
  dsimp only
  rw [hC]
  refine ⟨?_, change_rows σ _ hU.2 B⟩
  intro y
  obtain ⟨z, hz⟩ := hU.2 y
  obtain ⟨x, hx⟩ := hB z
  exact ⟨x, by rw [← mulVec_mulVec, hx, hz]⟩

end SmoothedSDP.Lattice
