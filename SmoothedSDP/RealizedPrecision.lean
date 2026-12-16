import SmoothedSDP.ShortCode

/-!
# Selecting precision from the realized length alone

Negating an instance and adding back the same digits recovers the
negative of the original instance. This bounds the unknown grid size
in terms of the observed length outside the short-code event.
-/
namespace SmoothedSDP
open Schedule

variable {n m ℓ : ℕ}

theorem ratBinarySize_neg (q : ℚ) : ratBinarySize (-q) = ratBinarySize q := by
  simp [ratBinarySize,Rat.neg_num,Rat.neg_den]

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)

theorem denseSize_neg_tuple : denseSize A₀ b (-A) = denseSize A₀ b A := by
  simp only [denseSize,coefficientSize,Pi.neg_apply,Matrix.neg_apply,ratBinarySize_neg]

theorem dense_dims (hn : 1 ≤ n) (hm : 1 ≤ m) :
    2 ≤ denseSize A₀ b A ∧ n ≤ denseSize A₀ b A ∧ m ≤ denseSize A₀ b A := by
  obtain ⟨hn',hm',_⟩ := gridSize_bounds A₀ b A hn hm (show gridSize A₀ b A 0 ≤
    denseSize A₀ b A by simp [gridSize])
  exact ⟨by unfold denseSize; omega,hn',hm'⟩

theorem reverse_dense (U : Perturbation n m ℓ) :
    denseSize A₀ b A ≤ 4 * (denseSize A₀ b (perturbedRat A U) + m * n * (n + 1) / 2 * ℓ) := by
  have he : perturbedRat (-perturbedRat A U) U = -A := by
    funext i
    ext j k
    simp [perturbedRat]
  have h := perturbed_denseSize A₀ b (-perturbedRat A U) U
  rwa [he,denseSize_neg_tuple,denseSize_neg_tuple] at h

theorem size_from_realization [NeZero n] [NeZero m] (U : Perturbation n m ℓ)
    (hl : ℓ ≤ denseSize A₀ b (perturbedRat A U)) :
    2 * gridSize A₀ b A ℓ ≤ (2 * denseSize A₀ b (perturbedRat A U)) ^ 6 := by
  let M := denseSize A₀ b (perturbedRat A U)
  obtain ⟨hM,hn,hm⟩ := dense_dims A₀ b (perturbedRat A U) (NeZero.pos n) (NeZero.pos m)
  have hc : n + 1 ≤ 2 * M := by unfold M; omega
  have hb : m * n * (n + 1) / 2 * ℓ ≤ 2 * M ^ 4 := by
    calc
      _ ≤ m * n * (n + 1) * ℓ := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ ≤ M * M * (2 * M) * M := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hm hn) hc) hl
      _ = _ := by ring
  have h₁ : M ≤ M ^ 6 := Nat.le_self_pow (by decide) _
  have h₄ : M ^ 4 ≤ M ^ 6 := Nat.pow_le_pow_right (by unfold M; omega) (by decide)
  have hr := reverse_dense A₀ b A U
  change 2 * (denseSize A₀ b A + m * n * (n + 1) / 2 * ℓ) ≤ (2 * M) ^ 6
  rw [mul_pow]
  norm_num
  unfold M at *
  omega

/-- One precision request. The exponent is deliberately loose. -/
def requestBits (M : ℕ) := (2 * M) ^ (6 * 266)

def tolerance (k : ℕ) : ℚ := ((2 : ℚ) ^ k)⁻¹

theorem tolerance_cast (k : ℕ) : (tolerance k : ℝ) = ((2 : ℝ) ^ k)⁻¹ := by
  simp [tolerance]

set_option exponentiation.threshold 270 in
theorem request_adequate [NeZero n] [NeZero m] (U : Perturbation n m ℓ)
    (hl : ℓ ≤ denseSize A₀ b (perturbedRat A U)) :
    (tolerance (requestBits (denseSize A₀ b (perturbedRat A U))) : ℝ) ≤
      precision n (gridSize A₀ b A ℓ) / 2 := by
  obtain ⟨hM,hn,_⟩ := dense_dims A₀ b A (NeZero.pos n) (NeZero.pos m)
  have h : denseSize A₀ b A ≤ gridSize A₀ b A ℓ := Nat.le_add_right _ _
  obtain ⟨j,hj,hpow⟩ := precision_stage (hn.trans h) (hM.trans h)
  rw [tolerance_cast, requestBits, pow_mul]
  refine le_trans ?_ hj
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ one_le_two (hpow.trans (Nat.pow_le_pow_left
      (size_from_realization A₀ b A U hl) _)))

end SmoothedSDP
