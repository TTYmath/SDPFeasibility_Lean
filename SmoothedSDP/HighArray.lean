import SmoothedSDP.FromContacts
import SmoothedSDP.KernelSplit

/-!
# Integer arrays and cross inequalities in Appendix C

The columns of an array enumerate independent unordered pairs. The
coefficient vector carries both off-diagonal terms of the trace, so
passing from matrices to arrays introduces no extra factor.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Sign Contact

variable {n m ℓ N : ℕ}

def digitArray (U : Perturbation n m ℓ) : Matrix (Fin m) (Fin (triangleDim n)) ℤ :=
  Matrix.of fun i j => ((U i ((Fintype.equivFin _).symm j)).val : ℤ)

theorem digitArray_injective (n m ℓ : ℕ) :
    Function.Injective (digitArray (n := n) (m := m) (ℓ := ℓ)) := by
  intro U V h
  funext i c
  have he := congrArg (fun M : Matrix (Fin m) (Fin (triangleDim n)) ℤ =>
    M i (Fintype.equivFin _ c)) h
  simp only [digitArray, of_apply, Equiv.symm_apply_apply, Int.ofNat_inj] at he
  exact Fin.ext he

theorem digitArray_bounds (U : Perturbation n m ℓ) (i : Fin m) (j : Fin (triangleDim n)) :
    0 ≤ digitArray U i j ∧ digitArray U i j < (2 : ℤ) ^ ℓ := by
  rw [digitArray, of_apply]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (U i ((Fintype.equivFin _).symm j)).isLt⟩

theorem card_perturbation (n m ℓ : ℕ) :
    Fintype.card (Perturbation n m ℓ) = (2 ^ ℓ) ^ (m * triangleDim n) := by
  simp only [Perturbation, Grid.Sample, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm _ m]

theorem digitArray_mulVec (U : Perturbation n m ℓ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) :
    (toReal (digitArray U) *ᵥ matrixCoords Y) i = (Grid.noise (U i) * Y).trace := by
  rw [Grid.noise_eq_fromEntries, Grid.trace_fromEntries, dotProduct,
    ← (Fintype.equivFin (Sym2 (Fin n))).symm.sum_comp]
  simp only [mulVec, dotProduct, toReal, digitArray, Matrix.map_apply, of_apply,
    Int.cast_natCast, matrixCoords]

theorem digitArray_sub (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (U V : Perturbation n m ℓ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    toReal (digitArray U - digitArray V) *ᵥ matrixCoords Y =
      constraints (perturbed A U) Y - constraints (perturbed A V) Y := by
  have h : toReal (digitArray U - digitArray V) =
      toReal (digitArray U) - toReal (digitArray V) := by
    ext
    simp only [toReal, Matrix.map_apply, Matrix.sub_apply, Int.cast_sub]
  rw [h, sub_mulVec]
  funext i
  simp only [Pi.sub_apply, digitArray_mulVec, constraints, perturbed, Matrix.add_mul,
    Matrix.trace_add, add_sub_add_left_eq_sub]

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
  {A₀ : Matrix (Fin n) (Fin n) ℝ} {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian}
  {b : Fin m → ℝ} {dual : Bool} {w : Contacts hA h₀ b dual N ℓ}

/-- Equation (52) for the same simultaneous contacts as in the reduction. -/
theorem array_pair (h : Cross w) (U V : ↥(badGrid hA h₀ b dual N ℓ)) :
    (w V).x ⬝ᵥ toReal (digitArray U.val - digitArray V.val) *ᵥ matrixCoords (w U).Y ≤
      (contactRadius n N ^ 10)⁻¹ := by
  rw [digitArray_sub A]
  exact h U V

end SmoothedSDP.Lattice
