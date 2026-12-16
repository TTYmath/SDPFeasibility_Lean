import SmoothedSDP.Grid
import SmoothedSDP.Sign

/-!
# Orthogonality and the two perturbations in (split)

The matrix entries drawn on the grid are indexed by unordered pairs. The
trace pairing with a symmetric matrix therefore weights an off-diagonal
coordinate twice. Both perturbations use the same operation of adding a
linear combination of matrices to each row.
-/

noncomputable section
namespace SmoothedSDP.Grid

open Matrix Finset
open SmoothedSDP.Sign

variable {n m r W : ℕ}

/-- Symmetric matrix determined by its ordinary upper triangle. -/
def fromEntries (u : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => u s(i, j)

theorem fromEntries_symm (u : Sym2 (Fin n) → ℝ) : (fromEntries u).IsSymm := by
  ext i j
  exact congrArg u (Sym2.eq_swap (a := j) (b := i))

theorem noise_eq_fromEntries (u : Sym2 (Fin n) → Fin W) :
    noise u = fromEntries (fun p => ((u p).val : ℝ)) := rfl

/-- The coefficient of each independent perturbation in the trace pairing. -/
def traceCoeff (Y : Matrix (Fin n) (Fin n) ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => if i = j then Y i j else Y i j + Y j i, by
    intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h, add_comm]⟩

theorem traceCoeff_apply {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm)
    (i j : Fin n) : traceCoeff Y s(i,j) = if i = j then Y i j else 2 * Y i j := by
  change (if i = j then Y i j else Y i j + Y j i) = _
  rw [hY.apply i j, two_mul]

/-- Group the ordered pairs in a trace into singleton diagonal fibers and
two-element off-diagonal fibers. -/
theorem trace_fromEntries (u : Sym2 (Fin n) → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (fromEntries u * Y).trace = u ⬝ᵥ traceCoeff Y := by
  let f : Fin n × Fin n → ℝ := fun p => u s(p.1,p.2) * Y p.2 p.1
  let g : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1,p.2)
  have heq : (fromEntries u * Y).trace = ∑ p, f p := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [heq, ← sum_fiberwise univ g f]
  apply sum_congr rfl
  intro q _
  induction q using Sym2.ind with
  | _ i j =>
    have hf : {p ∈ (univ : Finset (Fin n × Fin n)) | g p = s(i,j)} =
        {(i,j),(j,i)} := by
      ext p
      simp [g]
    rw [hf]
    by_cases h : i = j
    · subst j
      simp [f, traceCoeff]
    · rw [sum_pair (show (i,j) ≠ (j,i) from mt (congrArg Prod.fst) h)]
      simp only [f, traceCoeff, Sym2.lift_mk, h, if_false, Sym2.eq_swap (a := j) (b := i)]
      ring

/-- The perturbation in either row of (split). -/
def shiftRows (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (P : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  A i + ∑ k, B i k • P k

theorem shiftRows_symm {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (B : Matrix (Fin m) (Fin r) ℝ)
    {P : Fin r → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ k, (P k).IsSymm)
    (i : Fin m) : (shiftRows A B P i).IsSymm := by
  simp only [shiftRows, Matrix.IsSymm, transpose_add, transpose_sum, transpose_smul,
    (hA i).eq, fun k => (hP k).eq]

/-- First row of (split). For the projected vector the new matrices
contribute a zero pencil, independently of the second draw. -/
theorem split_pencil (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (P : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin m → ℝ) (hx : Bᵀ *ᵥ x₀ = 0) :
    pencil (shiftRows A B P) x₀ = pencil A x₀ := by
  have h (k : Fin r) : ∑ i, x₀ i * B i k = 0 := by
    simpa only [mulVec, dotProduct, transpose_apply, mul_comm, Pi.zero_apply]
      using congrFun hx k
  simp only [pencil, shiftRows, smul_add, Finset.smul_sum, smul_smul, sum_add_distrib]
  rw [sum_comm (f := fun i k => (x₀ i * B i k) • P k)]
  simp only [← Finset.sum_smul, h, zero_smul, sum_const_zero, add_zero]

/-- Second row of (split). The new matrices leave the vector of traces
against the projected matrix unchanged. -/
theorem split_constraints (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (B : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ : Matrix (Fin n) (Fin n) ℝ) (hy : ∀ k, (B k * Y₀).trace = 0) :
    constraints (shiftRows A P B) Y₀ = constraints A Y₀ := by
  funext i
  simp only [constraints, shiftRows, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul,
    trace_add, trace_sum, trace_smul, hy, smul_zero, sum_const_zero, add_zero]

/-- In the second case the columns of B give ordinary upper triangles.
Orthogonality in coefficient coordinates is exactly the required trace condition. -/
theorem split_constraints_of_orthogonal (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Sym2 (Fin n)) (Fin r) ℝ)
    (Y₀ : Matrix (Fin n) (Fin n) ℝ) (hy : Bᵀ *ᵥ traceCoeff Y₀ = 0) :
    constraints (shiftRows A P (fun k => fromEntries (Bᵀ k))) Y₀ = constraints A Y₀ := by
  apply split_constraints
  intro k
  rw [trace_fromEntries]
  exact congrFun hy k

/-! ## Integer coordinates for the comparison of the two grids -/

/-- Integer shift on the product grid. In the second case the roles of
the fixed coefficients and the random entries are interchanged. -/
def integerShift (B : Matrix (Fin m) (Fin r) ℤ) (P : Fin r → Sym2 (Fin n) → ℤ)
    (a : Fin m × Sym2 (Fin n)) : ℤ :=
  ∑ k, B a.1 k * P k a.2

/-- Convert the independent integer coordinates to the tuple of symmetric
real matrices used in the SDP. -/
def gridRows (U : Fin m × Sym2 (Fin n) → ℤ) (i : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  fromEntries (fun p => (U (i,p) : ℝ))

theorem gridRows_shift (V : Fin m × Sym2 (Fin n) → ℤ)
    (B : Matrix (Fin m) (Fin r) ℤ) (P : Fin r → Sym2 (Fin n) → ℤ) :
    gridRows (V + integerShift B P) =
      shiftRows (gridRows V) (B.map (fun z => (z : ℝ)))
        (fun k => fromEntries (fun p => (P k p : ℝ))) := by
  funext i
  ext a b
  simp only [gridRows, Pi.add_apply, integerShift, shiftRows, fromEntries, of_apply,
    Int.cast_add, Int.cast_sum, Int.cast_mul, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Entrywise absolute bounds suffice for the integer shift in
`grid_comparison`. No cancellation in the sum is assumed. -/
theorem integerShift_le {B : Matrix (Fin m) (Fin r) ℤ} {P : Fin r → Sym2 (Fin n) → ℤ}
    {b p L : ℕ} (hb : ∀ i k, |B i k| ≤ (b : ℤ))
    (hp : ∀ k j, |P k j| ≤ (p : ℤ)) (hsize : r * b * p ≤ L)
    (a : Fin m × Sym2 (Fin n)) : |integerShift B P a| ≤ (L : ℤ) := by
  calc
    _ ≤ ∑ k, |B a.1 k * P k a.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin r, (b : ℤ) * p := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hb _ _) (hp _ _) (abs_nonneg _) (by positivity)
    _ = (r : ℤ) * b * p := by simp [mul_assoc]
    _ ≤ _ := by exact_mod_cast hsize

/-- The manuscript uses exponents 0.08 and 0.30 in either order. The
factor counting the summands costs at most another 0.12 in the exponent
as soon as W ≥ n^17. -/
theorem shift_size {b p : ℕ} {x y : ℝ} (hn : 1 ≤ n) (hr : r ≤ n ^ 2)
    (hW : n ^ 17 ≤ W) (hxy : x + y ≤ 38 / 100)
    (hb : (b : ℝ) ≤ (W : ℝ) ^ x) (hp : (p : ℝ) ≤ (W : ℝ) ^ y) :
    r * b * p ≤ ⌈Real.sqrt W⌉₊ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hW' : (n : ℝ) ^ 17 ≤ W := by exact_mod_cast hW
  have hW₁ : 1 ≤ (W : ℝ) := (one_le_pow₀ hn').trans hW'
  have hW₀ : 0 < (W : ℝ) := zero_lt_one.trans_le hW₁
  have hr' : (r : ℝ) ≤ (W : ℝ) ^ (12 / 100 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ 2 := by exact_mod_cast hr
      _ ≤ ((n : ℝ) ^ 17) ^ (12 / 100 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hW' (by norm_num)
  have hle : (r : ℝ) * b * p ≤ Real.sqrt W := by
    refine (mul_le_mul (mul_le_mul hr' hb (by positivity) (by positivity))
      hp (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hW₀, ← Real.rpow_add hW₀, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hW₁ (by linarith)
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- Comparison of matrix events on the original and perturbed grids.
The independent draw t may determine either B or P. Its only restriction
here is the entrywise bound, so the result applies to both rows of (split). -/
theorem split_grid_comparison {Ψ : Type} [Fintype Ψ] [Nonempty Ψ]
    {b p : ℕ} {x y : ℝ} (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hr : r ≤ n ^ 2)
    (hW : n ^ 17 ≤ W) (hxy : x + y ≤ 38 / 100)
    (hb : (b : ℝ) ≤ (W : ℝ) ^ x) (hp : (p : ℝ) ≤ (W : ℝ) ^ y)
    (B : Ψ → Matrix (Fin m) (Fin r) ℤ) (P : Ψ → Fin r → Sym2 (Fin n) → ℤ)
    (hB : ∀ t i k, |B t i k| ≤ (b : ℤ)) (hP : ∀ t k j, |P t k j| ≤ (p : ℤ))
    (Q : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Prop) :
    prob (fun U : Fin m × Sym2 (Fin n) → Fin W =>
      Q (fun i => noise (fun j => U (i,j)))) ≤
    2 * prob (fun w : (Fin m × Sym2 (Fin n) → Fin (W + 2 * ⌈Real.sqrt W⌉₊)) × Ψ =>
      Q (shiftRows (gridRows (fun a => ((w.1 a).val : ℤ) - ⌈Real.sqrt W⌉₊))
        ((B w.2).map (fun z => (z : ℝ)))
        (fun k => fromEntries (fun j => (P w.2 k j : ℝ))))) := by
  have hD : Fintype.card (Fin m × Sym2 (Fin n)) ≤ n ^ 4 := by
    rw [Fintype.card_prod, Sym2.card, Fintype.card_fin, Fintype.card_fin,
      Nat.choose_two_right, Nat.add_sub_cancel, show n ^ 4 = n ^ 2 * n ^ 2 by ring]
    exact Nat.mul_le_mul hm (Nat.div_le_of_le_mul (by nlinarith))
  have hn₀ : 0 < n := by omega
  have hW₀ : 0 < W := (show 0 < n ^ 17 by positivity).trans_le hW
  have hs := grid_size_sufficient hn hD
    ((Nat.pow_le_pow_right hn₀ (show 14 ≤ 17 by decide)).trans hW)
  have hshift := shift_size (by omega : 1 ≤ n) hr hW hxy hb hp
  have h := grid_comparison hW₀ hs (fun t => integerShift (B t) (P t))
    (fun t => integerShift_le (hB t) (hP t) hshift)
    (fun U => Q (gridRows U))
  simp only [← gridRows_shift]
  have hgrid (U : Fin m × Sym2 (Fin n) → Fin W) :
      gridRows (fun a => ((U a).val : ℤ)) = (fun i => noise (fun j => U (i,j))) := by
    funext i
    ext a b
    simp only [gridRows, fromEntries, noise, of_apply, Int.cast_natCast]
  simp only [hgrid] at h
  exact h

end SmoothedSDP.Grid
