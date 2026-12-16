import SmoothedSDP.SlackWorkSlice

/-!
# Preprocessing budget in the rational formula model

A primitive is one formula node (including a read or literal), an output
write, or an indexed-loop step. The model charges the h-th power of the
operand-length budget per primitive, with indexing overhead included.
This is a parameter for the primitive implementation, not a Turing-machine
simulation. The count includes all primal and dual faces, repeated entries,
both radii, dimension headers and the objective-recovery offset.
-/

namespace SmoothedSDP
open Weak

variable {n m M : ℕ}

namespace Weak

/-- One direct scalar computation and a write per entry. The three final
scalars are the two radii and the objective-recovery offset. -/
def sliceOps (n m i j : ℕ) : ℕ :=
  (2 * i + 1) + (2 * j + 1) +
    (i * (j * j + 1) + 2 * (j * j) + 3) * (fieldOps n m + 1)

/-- The primal and dual slack matrices have order at most n + 2(m+1). -/
def totalOps (n m : ℕ) : ℕ :=
  let j := n + 2 * (m + 1)
  (4 * m + 1) * sliceOps n m (j * j) j

/-- Sum of the individual counts, including both kinds of faces. -/
theorem totalOps_covers (n m : ℕ) :
    let p := Fintype.card (PrimalIndex n m)
    let d := Fintype.card (DualIndex n m)
    (∑ _ : PrimalFace m, sliceOps n m (p * p) p) +
      (∑ _ : DualFace m, sliceOps n m (d * d) d) ≤ totalOps n m := by
  simp only [Finset.sum_const, Finset.card_univ, card_primal_faces, card_dual_faces,
    primalIndex_card, dualIndex_card, smul_eq_mul, totalOps]
  rw [show 4 * m + 1 = 2 * m + (2 * m + 1) by omega, add_mul (2*m) (2*m+1)]
  unfold sliceOps
  have hp : n + (m * 2 + 1) ≤ n + 2 * (m + 1) := by omega
  have hd : n + (m + 1) * 2 ≤ n + 2 * (m + 1) := by omega
  gcongr

/-- Every intermediate value in a scalar formula has this bit budget. -/
def primitiveBits (n m M : ℕ) := 3 + 4 * ((2 * M + 4) * fieldOps n m + 1)

theorem Program.intermediate {t : ℕ} {f : Data n m → ℚ}
    (h : Program t f) (ht : t ≤ fieldOps n m) (d : Data n m) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hs : denseSize d.A d.b d.X ≤ M) : ratBinarySize (f d) ≤ primitiveBits n m M :=
  ((h.mono ht).bounded d hn hm hs).bits

private theorem field_mono (hn : n ≤ M) (hm : m ≤ M) : fieldOps n m ≤ fieldOps M M := by
  unfold fieldOps evalOps scaleOps
  gcongr

theorem primitiveBits_bound (hM : 2 ≤ M) (hn : n ≤ M) (hm : m ≤ M) :
    primitiveBits n m M ≤ M ^ 40 := by
  have h : primitiveBits M M M ≤ 2 ^ 30 * M ^ 6 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hM
    rw [hk]
    unfold primitiveBits fieldOps evalOps scaleOps
    ring_nf
    linarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
      Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
  calc
    _ ≤ primitiveBits M M M := by unfold primitiveBits; have := field_mono hn hm; gcongr
    _ ≤ _ := h.trans (by
      rw [show 40 = 34 + 6 by decide, pow_add]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hM 30).trans
        (Nat.pow_le_pow_right (by omega) (by decide))))

theorem totalOps_bound (hM : 2 ≤ M) (hn : n ≤ M) (hm : m ≤ M) :
    totalOps n m ≤ M ^ 40 := by
  have h : totalOps M M ≤ 2 ^ 30 * M ^ 10 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hM
    rw [hk]
    unfold totalOps sliceOps fieldOps evalOps scaleOps
    ring_nf
    linarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
      Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7), Nat.zero_le (k ^ 8),
      Nat.zero_le (k ^ 9), Nat.zero_le (k ^ 10)]
  calc
    _ ≤ totalOps M M := by
      simp only [totalOps, sliceOps]
      have := field_mono hn hm
      gcongr
    _ ≤ _ := h.trans (by
      rw [show 40 = 30 + 10 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM _))

end Weak

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

def slackWork (h : ℕ) : ℕ :=
  totalOps n m * primitiveBits n m (denseSize A₀ b X) ^ h

def slackExponent (h : ℕ) := 40 + 40 * h

theorem slackWork_bound (hn : 1 ≤ n) (hm : 1 ≤ m) (h : ℕ) :
    slackWork A₀ b X h ≤ (denseSize A₀ b X) ^ slackExponent h := by
  obtain ⟨hM, hn', hm', _⟩ := dense_bounds A₀ b X hn hm le_rfl
  rw [slackExponent, pow_add, pow_mul]
  exact Nat.mul_le_mul (totalOps_bound hM hn' hm')
    (Nat.pow_le_pow_left (primitiveBits_bound hM hn' hm') _)

theorem slackWork_le (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : denseSize A₀ b X ≤ M) (h : ℕ) :
    slackWork A₀ b X h ≤ M ^ slackExponent h :=
  (slackWork_bound A₀ b X hn hm h).trans (Nat.pow_le_pow_left hs _)


/-- Uniform formulas for every emitted scalar, a length bound for every
intermediate scalar, and the total charge for any per-operation cost
below the prescribed polynomial, with both face families included. -/
def SlackCertificate (h : ℕ) : Prop :=
  let M := denseSize A₀ b X
  let p := Fintype.card (PrimalIndex n m)
  let d := Fintype.card (DualIndex n m)
  (∀ f : PrimalFace m, Emits (fun a : Data n m => primalSlice a.A a.b a.X f)) ∧
  (∀ f : DualFace m, Emits (fun a : Data n m => dualSlice a.A a.b a.X f)) ∧
  (∀ t (q : Data n m → ℚ), Program t q → t ≤ fieldOps n m →
    ratBinarySize (q ⟨A₀, b, X⟩) ≤ primitiveBits n m M) ∧
  primitiveBits n m M ≤ M ^ 40 ∧
  (∀ cost : ℕ, cost ≤ primitiveBits n m M ^ h →
    ((∑ _ : PrimalFace m, sliceOps n m (p * p) p) +
     (∑ _ : DualFace m, sliceOps n m (d * d) d)) * cost ≤ slackWork A₀ b X h)

theorem slackCertificate (hn : 1 ≤ n) (hm : 1 ≤ m) (h : ℕ) :
    slackWork A₀ b X h ≤ (denseSize A₀ b X) ^ slackExponent h ∧ SlackCertificate A₀ b X h := by
  obtain ⟨hM, hn', hm', _⟩ := dense_bounds A₀ b X hn hm le_rfl
  exact ⟨slackWork_bound A₀ b X hn hm h, primal_emits n, dual_emits n,
    fun _ _ hq ht => hq.intermediate ht ⟨A₀, b, X⟩ hn hm le_rfl,
    primitiveBits_bound hM hn' hm',
    fun _ hc => Nat.mul_le_mul (totalOps_covers n m) hc⟩

end SmoothedSDP
