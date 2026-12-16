import SmoothedSDP.PivotOrder

/-!
# Factorization along a largest-diagonal pivot order

The columns of L are the residual columns divided by their pivots.
Rows retain their original indices, while columns follow the order σ.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}

private def prior (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin i.val ↪ Fin n :=
  ⟨«prefix» σ i.val i.isLt.le, prefix_injective σ _ _⟩

/-- Subtract the optimal predictor supported on the earlier indices. -/
private def stepVector (H : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Fin n → ℝ :=
  let u := prior σ i
  Pi.single (σ i) 1 - scatter u ((H.submatrix u u)⁻¹ *ᵥ crossColumn H u (σ i))

private theorem stepVector_ne_zero (H : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : stepVector H σ i ≠ 0 := by
  have hi : σ i ∉ Set.range (prior σ i) := by
    rintro ⟨a, ha⟩
    exact a.isLt.ne (congrArg Fin.val (σ.injective ha))
  intro h
  have h₁ := congrFun h (σ i)
  simp [stepVector, scatter, Function.extend_apply' _ _ _ hi] at h₁

private theorem mul_stepVector (hp : H.PosDef) (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    (H *ᵥ stepVector H σ i) k = pivotResidual H («prefix» σ i.val i.isLt.le) k (σ i) := by
  let u := prior σ i
  have hrow : (H.submatrix id u).row k = crossColumn H u k :=
    funext fun a => (isHermitian_iff_isSymm.mp hp.isHermitian).apply (u a) k
  unfold stepVector
  dsimp only
  rw [mulVec_sub, mulVec_single_one, mulVec_scatter, Pi.sub_apply]
  change H k (σ i) - (H.submatrix id u).row k ⬝ᵥ _ = _
  rw [hrow]
  rfl

private theorem mul_stepVector_zero (hp : H.PosDef) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) : (H *ᵥ stepVector H σ j) (σ i) = 0 := by
  rw [mul_stepVector hp]
  exact pivotResidual_zero hp (prefix_injective σ j.val j.isLt.le) ⟨i.val, hij⟩ (σ j)

/-- A vector supported on previous indices pairs to zero with the
residual column, including the case of equal pivot indices. -/
private theorem step_dot_of_le (hp : H.PosDef) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≤ j) :
    stepVector H σ i ⬝ᵥ H *ᵥ stepVector H σ j = (H *ᵥ stepVector H σ j) (σ i) := by
  have hz (x : Fin i.val → ℝ) : scatter (prior σ i) x ⬝ᵥ H *ᵥ stepVector H σ j = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ Set.range (prior σ i)
    · obtain ⟨a, rfl⟩ := hk
      have hal : Fin.castLE i.isLt.le a < j :=
        (show Fin.castLE i.isLt.le a < i from a.isLt).trans_le hij
      exact mul_eq_zero_of_right _ (mul_stepVector_zero hp σ hal)
    · simp only [scatter, Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_mul]
  conv_lhs => lhs; unfold stepVector
  rw [sub_dotProduct, single_dotProduct, one_mul, hz, sub_zero]

/-- Positivity holds in any order, even for pivots below the last cutoff. -/
theorem pivotValue_pos (hp : H.PosDef) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    0 < pivotValue H σ i := by
  have h := hp.dotProduct_mulVec_pos (stepVector_ne_zero H σ i)
  rw [star_trivial, step_dot_of_le hp σ le_rfl, mul_stepVector hp] at h
  exact h

private theorem step_dot (hp : H.PosDef) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    stepVector H σ i ⬝ᵥ H *ᵥ stepVector H σ j =
      if i = j then pivotValue H σ j else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [if_neg hij.ne, step_dot_of_le hp σ hij.le, mul_stepVector_zero hp σ hij]
  · rw [if_pos rfl, step_dot_of_le hp σ le_rfl, mul_stepVector hp]
    rfl
  · rw [if_neg hji.ne', dotProduct_mulVec, ← mulVec_transpose,
      (isHermitian_iff_isSymm.mp hp.isHermitian).eq, dotProduct_comm,
      step_dot_of_le hp σ hji.le, mul_stepVector_zero hp σ hji]

/-- LDLᵀ in original row coordinates. Greedy pivoting ensures that the
unit lower triangular factor in pivot order has entries bounded by one. -/
theorem pivot_ldl (hp : H.PosDef) (ho : LargestPivots H σ) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, H = L * diagonal (pivotValue H σ) * Lᵀ ∧
      (∀ i, L (σ i) i = 1) ∧ (∀ i j, i < j → L (σ i) j = 0) ∧
      (∀ i j, |L i j| ≤ 1) ∧ (∀ i, 0 < pivotValue H σ i) := by
  let V := Matrix.of fun i j => stepVector H σ j i
  let L := Matrix.of fun i j => (pivotValue H σ j)⁻¹ * (H *ᵥ stepVector H σ j) i
  have hpos := pivotValue_pos hp σ
  have hVL : Vᵀ * L = 1 := by
    ext i j
    change stepVector H σ i ⬝ᵥ (pivotValue H σ j)⁻¹ • (H *ᵥ stepVector H σ j) = _
    rw [dotProduct_smul, smul_eq_mul, step_dot hp, Matrix.one_apply]
    split
    · exact inv_mul_cancel₀ (hpos j).ne'
    · exact mul_zero _
  have hVL' : V * Lᵀ = 1 := by
    have h := congrArg Matrix.transpose (mul_eq_one_comm.mp hVL)
    rwa [transpose_mul, transpose_transpose, transpose_one] at h
  have hLD : L * diagonal (pivotValue H σ) = H * V := by
    ext i j
    rw [mul_diagonal]
    change (pivotValue H σ j)⁻¹ * (H *ᵥ stepVector H σ j) i * pivotValue H σ j =
      (H *ᵥ stepVector H σ j) i
    rw [mul_right_comm, inv_mul_cancel₀ (hpos j).ne', one_mul]
  refine ⟨L, ?_, ?_, ?_, ?_, hpos⟩
  · rw [hLD, Matrix.mul_assoc, hVL', Matrix.mul_one]
  · intro i
    rw [show L (σ i) i = _ from Matrix.of_apply _ _ _, mul_stepVector hp]
    exact inv_mul_cancel₀ (hpos i).ne'
  · intro i j hij
    simp only [L, Matrix.of_apply, mul_stepVector_zero hp σ hij, mul_zero]
  · intro i j
    simp only [L, Matrix.of_apply, abs_mul, abs_inv, abs_of_pos (hpos j), mul_stepVector hp]
    rw [inv_mul_le_iff₀ (hpos j), mul_one]
    exact pivotResidual_bound hp (prefix_injective σ _ _) (ho j i) le_rfl

end SmoothedSDP.Lattice
