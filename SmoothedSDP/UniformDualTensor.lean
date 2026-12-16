import SmoothedSDP.QEDual

/-!
# Dense interpolation input and output for the dual decision test

All grid points have integer coordinates. The sample values are integer
determinants. A common factorial multiplier clears the interpolation weights,
so the output table also has integer entries.
-/

noncomputable section
namespace SmoothedSDP.QE
open MvPolynomial Finset DualGrid

variable {n m : ℕ}

/-- The integer sample table, indexed by the entire tensor grid. -/
def sampleBuffer (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m) : Buffer n m :=
  fun y => (matrixAt A₀ X y).det

/-- Scaled coefficients of the polynomial interpolating an arbitrary
integer table, including the leading spectral coefficient. -/
def interpolate (T : Buffer n m) : Buffer n m :=
  fun p => ∑ y, T y * coeff (exponent p) (∏ i, factorInt i (y i))

theorem interpolate_cast (T : Buffer n m) (p : Point n m) :
    (interpolate T p : ℚ) =
      (weightDen n m : ℚ) * coeff (exponent p) (tensor fun y => (T y : ℚ)) := by
  rw [interpolate, Int.cast_sum, tensor, coeff_sum, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he := congrArg (coeff (exponent p)) (weight_cast y)
  rw [coeff_map, coeff_C_mul] at he
  rw [Int.cast_mul, coeff_C_mul]
  change _ * (Int.castRingHom ℚ) (coeff _ _) = _
  rw [he, mul_left_comm]

theorem interpolate_unique (T : Buffer n m) (P : MvPolynomial (Fin (m + 1)) ℚ)
    (hdeg : ∀ i, degreeOf i P ≤ n) (heval : ∀ y : Point n m, eval (node y) P = (T y : ℚ))
    (p : Point n m) :
    (interpolate T p : ℚ) = (weightDen n m : ℚ) * coeff (exponent p) P := by
  rw [interpolate_cast, tensor_reconstruct _ P hdeg heval]

theorem interpolate_bound (T : Buffer n m) {B : ℕ} (hT : ∀ y, |T y| ≤ (2 : ℤ) ^ B)
    (p : Point n m) :
    |interpolate T p| ≤ (2 : ℤ) ^ (n * (m + 1) + B + (n ^ 2 + n) * n * (m + 1)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Point n m, (2 : ℤ) ^ B * 2 ^ ((n ^ 2 + n) * n * (m + 1)) := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hT y) (weight_bound _ _) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const, card_univ, sample_count, nsmul_eq_mul, pow_add (2 : ℤ), pow_add _ _ B,
        mul_assoc ((2 : ℤ) ^ _)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := point_count (n := n) (m := m) le_rfl
      rw [sample_count] at h
      exact_mod_cast h

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

/-- The output coincides with the earlier streaming table, regardless
of how arithmetic is charged. -/
theorem interpolate_run {h : ℕ} (p : Preparation h) :
    interpolate (sampleBuffer A₀ X) = (run p A₀ b X).1 := by
  have h := (prepare_spec p A₀ b X _ (univ : Finset (Point n m)).nodup_toList).1
  simp only [toList_toFinset] at h
  rw [run, h]
  funext u
  simp only [interpolate, sampleBuffer, accumulate, cell_last]

theorem readout_interpolate :
    readout (interpolate (sampleBuffer A₀ X)) = dualSystem A₀ X := by
  funext j
  apply MvPolynomial.ext
  intro a
  rw [readout, coeff_sum]
  by_cases ha : ∃ v : Fin m → Fin (n + 1), tailPower v = a
  · obtain ⟨v, rfl⟩ := ha
    rw [sum_eq_single v, coeff_monomial, if_pos rfl, table_entry]
    · simp only [interpolate, sampleBuffer, accumulate, cell_last, slot_exponent]
    · intro w _ hw
      rw [coeff_monomial, if_neg (tailPower_injective.ne hw)]
    · simp
  · rw [sum_eq_zero (fun v _ => by rw [coeff_monomial, if_neg (fun he => ha ⟨v,he⟩)])]
    symm
    by_contra he
    obtain ⟨u,hu,_⟩ := table_complete A₀ X j a he
    apply ha
    refine ⟨fun i => u i.succ, ?_⟩
    ext i
    simpa [exponent, tailPower] using DFunLike.congr_fun hu i.succ

end SmoothedSDP.QE
