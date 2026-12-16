import SmoothedSDP.SlackCostEntries

/-!
# Dense encoding of the explicit equality systems for weak optimization

There is one equality for each ordered pair of matrix indices. We count
even the repeated and redundant equalities in the encoding.
-/

namespace SmoothedSDP.Weak
open Finset Matrix

variable {M : ℕ} {ι I J : Type}

def scalarExp (M : ℕ) := (3 * entry M + 2) * (M + 1) + entry M + 10
def scalarBits (M : ℕ) := 3 + 4 * (scalarExp M + 1)

/-- Number of bits when each scalar takes at most B bits. -/
def allBits (i j B : ℕ) :=
  (2 * i + 1) + (2 * j + 1) + i * (j * (j * B) + B) +
    j * (j * B) + j * (j * B) + B + B

private theorem allBits_le {j : ℕ} (hM : 2 ≤ M) (hj : j ≤ M + 2 * (M + 1)) :
    allBits (j * j) j (scalarBits M) ≤ M ^ 40 := by
  let s := M + 2 * (M + 1)
  have h : allBits (s * s) s (scalarBits M) ≤ 2 ^ 20 * M ^ 8 := by
    unfold s allBits scalarBits scalarExp entry lin coord
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hM
    rw [hk]
    ring_nf
    linarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
      Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7), Nat.zero_le (k ^ 8)]
  calc
    _ ≤ allBits (s * s) s (scalarBits M) := by unfold allBits s; gcongr
    _ ≤ _ := h.trans (by
      rw [show 40 = 32 + 8 by decide, pow_add]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hM 20).trans
        (Nat.pow_le_pow_right (by omega) (by decide))))

private theorem matrix_bits [Fintype J] (T : Matrix J J ℚ)
    (h : ∀ i j, BoundedRational (scalarExp M) (T i j : ℝ)) :
    matrixBits T ≤ Fintype.card J * (Fintype.card J * scalarBits M) := by
  calc
    _ ≤ ∑ _ : J, ∑ _ : J, scalarBits M :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => (h i j).bits
    _ = _ := by simp [sum_const]

private theorem slice_bits [Fintype I] [Fintype J] (S : Slice I J)
    (hl : ∀ k i j, BoundedRational (scalarExp M) (S.lhs k i j : ℝ))
    (hr : ∀ k, BoundedRational (scalarExp M) (S.rhs k : ℝ))
    (ho : ∀ i j, BoundedRational (scalarExp M) (S.objective i j : ℝ))
    (hc : ∀ i j, BoundedRational (scalarExp M) (S.center i j : ℝ))
    (hi : BoundedRational (scalarExp M) (S.inner : ℝ))
    (hR : BoundedRational (scalarExp M) (S.outer : ℝ)) :
    S.bits ≤ allBits (Fintype.card I) (Fintype.card J) (scalarBits M) := by
  have hs (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have he : (∑ i, (matrixBits (S.lhs i) + ratBinarySize (S.rhs i))) ≤
      Fintype.card I * (Fintype.card J * (Fintype.card J * scalarBits M) + scalarBits M) := by
    calc
      _ ≤ ∑ _ : I, (Fintype.card J * (Fintype.card J * scalarBits M) + scalarBits M) :=
        sum_le_sum fun i _ => Nat.add_le_add (matrix_bits _ (hl i)) (hr i).bits
      _ = _ := by simp [sum_const]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hs _)) 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hs _)) 1)) he)
    (matrix_bits _ ho)) (matrix_bits _ hc)) hi.bits) hR.bits

variable [DecidableEq J] [DecidableEq ι] [Fintype ι]

private theorem unit_small (a b i j : J) : BoundedRational 0 (unit a b i j : ℝ) := by
  rw [unit, Matrix.of_apply]
  split
  · rw [Rat.cast_one]; exact .one _
  · rw [Rat.cast_zero]; exact .zero _

private theorem symm_small (a b i j : J) :
    BoundedRational 2 (symmetricUnit a b i j : ℝ) := by
  rw [symmetricUnit, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add]
  exact BoundedRational.half.mul ((unit_small _ _ _ _).add (unit_small _ _ _ _))

theorem makeSlice_bits [Fintype J] (F : (ι → ℚ) → Matrix J J ℚ)
    (lower : ι → J) (c : ι → ℚ) (o : J) (D : ℚ)
    (hM : 2 ≤ M) (hι : Fintype.card ι ≤ M + 1) (hJ : Fintype.card J ≤ M + 2 * (M + 1))
    (hD : BoundedRational (3 * M + 2) (D : ℝ))
    (hc : ∀ i, BoundedRational (coord M) (c i : ℝ))
    (hF : ∀ u : ι → ℚ, (∀ i, BoundedRational (coord M) (u i : ℝ)) →
      ∀ i j, BoundedRational (entry M) (F u i j : ℝ)) :
    (makeSlice F lower c o D).bits ≤ M ^ 40 := by
  have hz (i j) : BoundedRational (entry M) (F 0 i j : ℝ) :=
    hF 0 (fun _ => by simp only [Pi.zero_apply, Rat.cast_zero]; exact .zero _) i j
  have hd (l i j) : BoundedRational (entry M + entry M + 1) (directions F l i j : ℝ) := by
    rw [directions, Matrix.sub_apply, Rat.cast_sub]
    refine (hF _ ?_ _ _).sub (hz _ _)
    intro a
    rw [Pi.single_apply]
    split
    · rw [Rat.cast_one]; exact .one _
    · rw [Rat.cast_zero]; exact .zero _
  refine le_trans (b := allBits (Fintype.card (J × J)) (Fintype.card J) (scalarBits M)) ?_
    (by rw [Fintype.card_prod]; exact allBits_le hM hJ)
  apply slice_bits
  · intro k i j
    change BoundedRational _ (equation F lower k i j : ℝ)
    simp only [equation, Matrix.sub_apply, Rat.cast_sub, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact ((symm_small _ _ _ _).sub (BoundedRational.sum fun l =>
      (hd l _ _).mul (unit_small _ _ _ _))).mono (by
        unfold scalarExp
        have h := Nat.mul_le_mul (by omega : entry M + entry M + 1 + 0 + 1 ≤ 3 * entry M + 2) hι
        omega)
  · intro k
    change BoundedRational _ (constant F lower k : ℝ)
    simp only [constant, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]
    exact ((hz _ _).sub (BoundedRational.sum fun l =>
      (hz (lower l) (lower l)).mul (hd l _ _))).mono (by
        unfold scalarExp
        have h := Nat.mul_le_mul (by omega :
          entry M + (entry M + entry M + 1) + 1 ≤ 3 * entry M + 2) hι
        omega)
  · intro i j
    exact (unit_small o o i j).mono (Nat.zero_le _)
  · intro i j
    exact (hF c hc i j).mono (by unfold scalarExp; omega)
  · change BoundedRational _ ((1 / 4 : ℚ) : ℝ)
    push_cast
    exact BoundedRational.quarter.mono (by unfold scalarExp; omega)
  · change BoundedRational _ ((5 * D ^ 3 : ℚ) : ℝ)
    push_cast
    rw [pow_succ, sq]
    exact (BoundedRational.five.mul ((hD.mul hD).mul hD)).mono (by
      unfold scalarExp entry coord
      omega)

end SmoothedSDP.Weak
