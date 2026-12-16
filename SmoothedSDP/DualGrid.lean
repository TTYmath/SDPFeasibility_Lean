import SmoothedSDP.DualGridPencil
import SmoothedSDP.DualSample

/-!
# Exact reconstruction of the dual inequalities from rational samples

The table is indexed by the integer spectral coordinate and the m
integer pencil coordinates. Every coefficient is an explicit rational
linear combination of the sampled determinants. The count below is a
bound on table entries, without a bit complexity claim.
-/

noncomputable section
namespace SmoothedSDP.DualGrid
open MvPolynomial Finset Matrix

variable {n m : ℕ}

abbrev Table (n m : ℕ) := (Fin (m + 1) → Fin (n + 1)) → ℚ

theorem sample_count (n m : ℕ) :
    Fintype.card (Fin (m + 1) → Fin (n + 1)) = (n + 1) ^ (m + 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem sample_bound (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Fintype.card (Fin (m + 1) → Fin (n + 1)) ≤ (2 * n) ^ (2 * m) := by
  rw [sample_count]
  exact (Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) (m + 1)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- Extract the coefficient of spectral degree j after interpolation.
All operations here take place over ℚ. -/
def coefficient (f : Table n m) (j : Fin n) : MvPolynomial (Fin m) ℚ :=
  (finSuccEquiv ℚ m (tensor f)).coeff j.val

/-- Formula for any requested scalar coefficient, with weights depending
only on the index and the grid. -/
theorem coefficient_formula (f : Table n m) (j : Fin n) (a : Fin m →₀ ℕ) :
    coeff a (coefficient f j) =
      ∑ y : Fin (m + 1) → Fin (n + 1),
        f y * coeff (Finsupp.cons j.val a) (∏ i, factor i (y i)) := by
  rw [coefficient, finSuccEquiv_coeff_coeff, tensor, coeff_sum]
  exact sum_congr rfl fun _ _ => coeff_C_mul _ _ _

/-- Interpret the recovered inequalities on real decision variables. -/
def realCoeff (f : Table n m) (j : Fin n) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.map (Rat.castHom ℝ) (coefficient f j)

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (A : Fin m → Matrix (Fin n) (Fin n) ℚ)

def samples : Table n m :=
  fun y => dualSample A₀ A (fun i => y i.succ) (y 0)

/-- The tensor formula reconstructs the entire rational determinant. -/
theorem recover_det : tensor (samples A₀ A) = pencilDet A₀ A := by
  refine tensor_reconstruct _ _ (fun i =>
    (degreeOf_le_totalDegree _ i).trans (pencilDet_degree A₀ A)) ?_
  intro y
  rw [eval_pencilDet]
  rfl

theorem recover_coeff (j : Fin n) :
    coefficient (samples A₀ A) j = (negativePencil A₀ A).charpoly.coeff j.val := by
  rw [coefficient, recover_det, pencilDet_charpoly]

theorem recover_realCoeff (j : Fin n) :
    realCoeff (samples A₀ A) j = (overReal A₀ A).charpoly.coeff j.val := by
  rw [realCoeff, recover_coeff, overReal, Matrix.charpoly_map, Polynomial.coeff_map]

theorem realCoeff_degree (j : Fin n) :
    (realCoeff (samples A₀ A) j).totalDegree ≤ n - j.val := by
  rw [recover_realCoeff]
  exact affine_charpoly_degree _ (overReal_degree A₀ A) j.val j.isLt.le

theorem coefficient_degree (j : Fin n) :
    (coefficient (samples A₀ A) j).totalDegree ≤ n - j.val := by
  have h := realCoeff_degree A₀ A j
  have hi : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  rwa [realCoeff, totalDegree, support_map_of_injective _ hi] at h

theorem eval_realCoeff (x : Fin m → ℝ) (j : Fin n) :
    eval x (realCoeff (samples A₀ A) j) =
      (-(A₀.map (Rat.cast : ℚ → ℝ) +
        Sign.pencil (fun i => (A i).map (Rat.cast : ℚ → ℝ)) x)).charpoly.coeff j.val := by
  rw [recover_realCoeff, ← overReal_eval, Matrix.charpoly_map, Polynomial.coeff_map]

/-- The reconstructed family satisfies the exact interpolation
specification of Appendix A. -/
theorem pencil_grid :
    PencilGrid (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (A i).map (Rat.cast : ℚ → ℝ))
      (realCoeff (samples A₀ A)) := by
  refine ⟨fun j => (realCoeff_degree A₀ A j).trans (Nat.sub_le _ _), ?_⟩
  intro y x
  refine ⟨(-(A₀.map (Rat.cast : ℚ → ℝ) +
    Sign.pencil (fun i => (A i).map (Rat.cast : ℚ → ℝ)) x)).charpoly,
    ?_, ?_, eval_realCoeff A₀ A x⟩
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · intro z
    rw [Matrix.eval_charpoly, sub_neg_eq_add]

theorem dual_iff (hA : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    Sign.Dual (fun i => (A i).map (Rat.cast : ℚ → ℝ)) (A₀.map (Rat.cast : ℚ → ℝ)) ↔
      ∃ x : Fin m → ℝ, ∀ j : Fin n, 0 ≤ eval x (realCoeff (samples A₀ A) j) :=
  (pencil_grid A₀ A).dual_iff hA h₀

end SmoothedSDP.DualGrid
