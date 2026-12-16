import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Integral coordinates on the quotient by an integer-spanned subspace

The image of the integer points in a real quotient is a finitely generated
torsion-free abelian group. A basis gives integral quotient coordinates. An
integral right inverse then identifies the real kernel and recovers the
integer coordinates of every integral vector in the real row space.
-/

namespace SmoothedSDP.Lattice

open Matrix

variable {p j : ℕ}

/-- Coordinatewise inclusion of the integer lattice. -/
private def embedInt : (Fin p → ℤ) →ₗ[ℤ] (Fin p → ℝ) where
  toFun z i := (z i : ℝ)
  map_add' z w := by ext i; simp
  map_smul' n z := by ext i; simp [zsmul_eq_mul]

/-- Integral coordinates of the image in the quotient. This step requires
no rationality assumption on the real subspace. -/
private theorem integer_quotient (L : Submodule ℝ (Fin p → ℝ)) :
    ∃ j : ℕ, ∃ Q : Matrix (Fin j) (Fin p) ℤ, Function.Surjective Q.mulVec ∧
      ∀ z : Fin p → ℤ, Q.mulVec z = 0 ↔ (fun i => (z i : ℝ)) ∈ L := by
  let f := (L.mkQ.restrictScalars ℤ).comp embedInt
  letI : Module.IsTorsionFree ℤ ((Fin p → ℝ) ⧸ L) := Module.IsTorsionFree.trans ℝ
  let e := (Module.finBasis ℤ (LinearMap.range f)).equivFun
  let g := e.toLinearMap.comp f.rangeRestrict
  refine ⟨_, LinearMap.toMatrix' g, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := f.surjective_rangeRestrict (e.symm y)
    refine ⟨z, ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change e (f.rangeRestrict z) = y
    rw [hz, e.apply_symm_apply]
  · intro z
    rw [LinearMap.toMatrix'_mulVec]
    change e (f.rangeRestrict z) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, ← LinearMap.mem_ker, LinearMap.ker_rangeRestrict,
      LinearMap.mem_ker]
    exact Submodule.Quotient.mk_eq_zero L

/-- Lift the standard basis to integral columns. -/
theorem integer_right_inverse (Q : Matrix (Fin j) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) :
    ∃ B : Matrix (Fin p) (Fin j) ℤ, Q * B = 1 := by
  choose z hz using fun k : Fin j => hQ (Pi.single k 1)
  refine ⟨Matrix.of fun r k => z k r, ?_⟩
  ext r k
  change Q.mulVec (z k) r = _
  rw [hz, Pi.single_apply, Matrix.one_apply]

private theorem cast_mulVec (Q : Matrix (Fin j) (Fin p) ℤ) (z : Fin p → ℤ) :
    (Q.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (z i : ℝ)) =
      fun k => ((Q.mulVec z k) : ℝ) := by
  ext k
  simp [Matrix.mulVec, dotProduct]

private theorem cast_mul (Q : Matrix (Fin j) (Fin p) ℤ) (B : Matrix (Fin p) (Fin j) ℤ) :
    (Q * B).map (Int.cast : ℤ → ℝ) =
      Q.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

/-- The real kernel is spanned by integral columns of the projection
`1 - B * Q`, where `B` is an integral right inverse. -/
private theorem real_kernel_le (L : Submodule ℝ (Fin p → ℝ))
    (Q : Matrix (Fin j) (Fin p) ℤ) (hQ : Function.Surjective Q.mulVec)
    (hz : ∀ z : Fin p → ℤ, Q.mulVec z = 0 → (fun i => (z i : ℝ)) ∈ L)
    (x : Fin p → ℝ) (hx : (Q.map (Int.cast : ℤ → ℝ)).mulVec x = 0) :
    x ∈ L := by
  obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
  let P : Matrix (Fin p) (Fin p) ℤ := 1 - B * Q
  have hP : Q * P = 0 := by
    simp [P, Matrix.mul_sub, ← Matrix.mul_assoc, hB]
  have hcol (k : Fin p) : (fun i => (P i k : ℝ)) ∈ L := by
    apply hz (fun i => P i k)
    ext r
    exact congrArg (fun A : Matrix (Fin j) (Fin p) ℤ => A r k) hP
  have hfix : (P.map (Int.cast : ℤ → ℝ)).mulVec x = x := by
    unfold P
    rw [Matrix.map_sub _ Int.cast_sub, Matrix.map_one _ Int.cast_zero Int.cast_one, cast_mul,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      sub_zero]
  have hsum : (P.map (Int.cast : ℤ → ℝ)).mulVec x =
      ∑ k, x k • (fun i => (P i k : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← hfix, hsum]
  exact L.sum_mem fun k _ => L.smul_mem (x k) (hcol k)

/-- The real quotient by a subspace spanned by integral vectors admits
integral coordinates in which the image of the integer lattice is all of
`ℤ^j`. -/
theorem primitive_quotient (L : Submodule ℝ (Fin p → ℝ))
    (hL : ∃ s : Set (Fin p → ℤ),
      L = Submodule.span ℝ ((fun z : Fin p → ℤ => fun i => (z i : ℝ)) '' s)) :
    ∃ j : ℕ, ∃ Q : Matrix (Fin j) (Fin p) ℤ, Function.Surjective Q.mulVec ∧
      ∀ x : Fin p → ℝ, (Q.map (Int.cast : ℤ → ℝ)).mulVec x = 0 ↔ x ∈ L := by
  obtain ⟨j, Q, hQ, hz⟩ := integer_quotient L
  refine ⟨j, Q, hQ, fun x => ⟨real_kernel_le L Q hQ (fun z => (hz z).mp) x, ?_⟩⟩
  obtain ⟨s, hs⟩ := hL
  have hker : L ≤ LinearMap.ker (Q.map (Int.cast : ℤ → ℝ)).mulVecLin := by
    rw [hs, Submodule.span_le]
    rintro _ ⟨z, hzs, rfl⟩
    have hz0 := (hz z).mpr (hs.symm ▸ Submodule.subset_span (Set.mem_image_of_mem _ hzs))
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, cast_mulVec, hz0]
    ext k; simp
  exact fun hx => hker hx

/-- The rows of an integral surjection give a basis of all integer points
in its real row space. The coordinate vector is obtained by applying the
transpose of any integral right inverse. -/
theorem integer_row_basis (Q : Matrix (Fin j) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) (u : Fin p → ℤ)
    (hu : ∃ y : Fin j → ℝ, (Q.map (Int.cast : ℤ → ℝ)).transpose.mulVec y =
      (fun i => (u i : ℝ))) :
    ∃! a : Fin j → ℤ, Q.transpose.mulVec a = u := by
  obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
  have hT : B.transpose * Q.transpose = 1 := by
    rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  refine ⟨B.transpose.mulVec u, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hu
    have hY : (fun i => ((B.transpose.mulVec u i) : ℝ)) = y := by
      rw [← cast_mulVec, ← hy]
      change (B.transpose.map (Int.cast : ℤ → ℝ)).mulVec
        ((Q.transpose.map (Int.cast : ℤ → ℝ)).mulVec y) = y
      rw [Matrix.mulVec_mulVec, ← cast_mul, hT,
        Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]
    have hcast : (fun i => ((Q.transpose.mulVec (B.transpose.mulVec u) i) : ℝ)) =
        (fun i => (u i : ℝ)) := by
      rw [← cast_mulVec, hY]
      exact hy
    ext i
    exact Int.cast_injective (α := ℝ) (congrFun hcast i)
  · intro a ha
    rw [← ha, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]

end SmoothedSDP.Lattice
