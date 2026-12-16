import SmoothedSDP.KernelSplit

/-!
# Reindexing the first draw

The enlarged grid consists of independent rows of upper-triangular entries.
Reindexing turns each row into a vector in the coordinate order used for the
kernel, without changing the probability of any event.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Grid

variable {n m d H : ℕ}

/-- The first index selects the row. The second selects the independent
coordinate of the symmetric matrix in the order used by `matrixCoords`. -/
def firstReindex (n m H : ℕ) : FirstDraw n m H ≃
    (Fin m → Fin (triangleDim n) → Fin (H + 2 * ⌈Real.sqrt H⌉₊)) where
  toFun V j k := V (j, (Fintype.equivFin _).symm k)
  invFun u a := u a.1 (Fintype.equivFin _ a.2)
  left_inv V := by
    funext a
    simp
  right_inv u := by
    funext j k
    simp

@[simp] theorem firstReindex_apply (V : FirstDraw n m H) (j : Fin m)
    (k : Fin (triangleDim n)) :
    firstReindex n m H V j k = V (j, (Fintype.equivFin _).symm k) := rfl

@[simp] theorem firstReindex_symm_apply
    (u : Fin m → Fin (triangleDim n) → Fin (H + 2 * ⌈Real.sqrt H⌉₊))
    (j : Fin m) (c : Sym2 (Fin n)) :
    (firstReindex n m H).symm u (j, c) = u j (Fintype.equivFin _ c) := rfl

theorem prob_equiv_of_iff {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
    (e : Ω ≃ Ψ) {P : Ω → Prop} {R : Ψ → Prop} (h : ∀ x, P x ↔ R (e x)) :
    Grid.prob P = Grid.prob R := by
  unfold Grid.prob
  rw [Nat.card_congr (e.subtypeEquiv h), Fintype.card_congr e]

theorem prob_equiv {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
    (e : Ω ≃ Ψ) (P : Ω → Prop) :
    Grid.prob P = Grid.prob (fun y => P (e.symm y)) :=
  prob_equiv_of_iff e fun x => by simp

/-- The enlarged row width lies in the interval allowed by the interval bound. -/
theorem first_size (hn : 2 ≤ n) (hH : n ^ 17 ≤ H) :
    (H : ℝ) ^ (1 / 4 : ℝ) ≤ ((H + 2 * ⌈Real.sqrt H⌉₊ : ℕ) : ℝ) ∧
      ((H + 2 * ⌈Real.sqrt H⌉₊ : ℕ) : ℝ) ≤ 2 * H := by
  have hl : 16 ≤ H :=
    (show 16 ≤ (2 : ℕ) ^ 17 by decide).trans ((Nat.pow_le_pow_left hn _).trans hH)
  have hl' : 16 ≤ (H : ℝ) := by exact_mod_cast hl
  push_cast
  constructor
  · calc
      _ ≤ (H : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; exact le_add_of_nonneg_right (by positivity)
  · have hs : Real.sqrt H ≤ H / 4 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hl' (by positivity)]⟩
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (H : ℝ))]

/-- Each shifted entry is the centered first draw plus a coordinate of the
matrix product with the second draw. The kernel columns are ordinary upper
triangles and therefore do not introduce a factor of two. -/
theorem first_shift_entry (V : FirstDraw n m H) (P : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (j : Fin m) (i k : Fin n) :
    (shiftRows (firstRows V) P (kernelMatrix B) j) i k =
      ((V (j, s(i,k))).val : ℝ) - ⌈Real.sqrt H⌉₊ +
        (toReal B *ᵥ (P j)) (Fintype.equivFin _ s(i,k)) := by
  simp only [shiftRows, firstRows, gridRows, kernelMatrix, fromEntries, Matrix.of_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_natCast, toReal, mulVec, dotProduct, Matrix.map_apply, mul_comm]

/-- Entry formula in independent-row coordinates. -/
theorem first_shift_entry_reindex
    (u : Fin m → Fin (triangleDim n) → Fin (H + 2 * ⌈Real.sqrt H⌉₊))
    (P : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ)
    (j : Fin m) (i k : Fin n) :
    (shiftRows (firstRows ((firstReindex n m H).symm u)) P (kernelMatrix B) j) i k =
      ((u j (Fintype.equivFin _ s(i,k))).val : ℝ) - ⌈Real.sqrt H⌉₊ +
        (toReal B *ᵥ (P j)) (Fintype.equivFin _ s(i,k)) :=
  first_shift_entry _ P B j i k

end SmoothedSDP.Lattice
