import SmoothedSDP.QERun

/-!
# Charges for all determinant samples and interpolation layers
-/

noncomputable section
namespace SmoothedSDP.QE
open Finset DualGrid

variable {n m h M : ℕ}

private theorem scalar_count {u : ℕ} (hu : 1 ≤ u) (hM : 1 ≤ M) (hn : n ≤ M) (hm : m ≤ M) :
    (m + 1) * n ^ 2 + n + 2 * u +
      u * ((5 + 4 * m) * n ^ 2 + (3 + 5 * ((m + 1) * n)) * u + 1)
        ≤ u ^ 2 * (2 * M) ^ 5 := by
  have ht : ((M + 1) * M ^ 2 + M) + 2 +
      ((5 + 4 * M) * M ^ 2 + (3 + 5 * ((M + 1) * M)) + 1) ≤ (2 * M) ^ 5 := by
    have h₁ := Nat.pow_le_pow_right hM (by decide : 1 ≤ 5)
    have h₂ := Nat.pow_le_pow_right hM (by decide : 2 ≤ 5)
    have h₃ := Nat.pow_le_pow_right hM (by decide : 3 ≤ 5)
    rw [pow_one] at h₁
    ring_nf
    omega
  have hsq : u ≤ u ^ 2 := by simpa using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
  calc
    _ ≤ ((M + 1) * M ^ 2 + M) * u ^ 2 + 2 * u ^ 2 +
        u * ((5 + 4 * M) * M ^ 2 * u + (3 + 5 * ((M + 1) * M)) * u + u) := by
      apply Nat.add_le_add
      · apply Nat.add_le_add
        · exact le_trans (by gcongr : (m + 1) * n ^ 2 + n ≤ (M + 1) * M ^ 2 + M)
            (Nat.le_mul_of_pos_right _ (hu.trans hsq))
        · gcongr
      · apply Nat.mul_le_mul_left
        apply Nat.add_le_add _ hu
        apply Nat.add_le_add
        · exact le_trans (by gcongr : (5 + 4 * m) * n ^ 2 ≤ (5 + 4 * M) * M ^ 2)
            (Nat.le_mul_of_pos_right _ hu)
        · gcongr
    _ ≤ _ := by
      refine le_trans ?_ (Nat.mul_le_mul_left (u ^ 2) ht)
      exact le_of_eq (by ring)

def operationCount (n m : ℕ) := setupOps n m + ∑ y : Point n m, (sampleOps y + 1)

/-- The count treats one determinant as one job whose charge will use
the same (enlarged) length parameter as the elementary operations. -/
theorem operation_count (hn : 1 ≤ n) (hm : 1 ≤ m) (hnM : n ≤ M) (hmM : m ≤ M) :
    operationCount n m ≤ (2 * n) ^ (4 * m) * (2 * M) ^ 5 := by
  have hu : 1 ≤ Fintype.card (Point n m) := Fintype.card_pos
  simp only [operationCount, setupOps, sampleOps, matrixOps, layer_count, sum_const, card_univ,
    smul_eq_mul]
  refine (scalar_count hu (hn.trans hnM) hnM hmM).trans (Nat.mul_le_mul_right _ ?_)
  rw [show 4 * m = (2 * m) * 2 by ring, pow_mul]
  exact Nat.pow_le_pow_left (sample_bound hn hm) _

variable (p : Preparation h) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

theorem preparation_bound (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (run p A₀ b X).2 ≤ (2 * n) ^ (4 * m) * (2 * denseSize A₀ b X) ^ (5 + 5 * h) := by
  let M := denseSize A₀ b X
  let t := coeffBits M
  obtain ⟨hnM,hmM⟩ := dims A₀ b X hn hm
  have ht : 2 ≤ t := by unfold t coeffBits; omega
  have hnt : n ≤ t := hnM.trans (by unfold t coeffBits M; omega)
  have hb : rate p A₀ b X ≤ t ^ h := p.basic t ht
  have hd (y : Point n m) : p.determinant (matrixAt A₀ X y) ≤ t ^ h :=
    p.det _ ht hnt (matrixAt_size A₀ b X hn hm y)
  have htM : t ≤ (2 * M) ^ 5 := le_trans (Nat.le_add_left t _) (coeffBits_bound (hn.trans hnM))
  rw [run_cost]
  calc
    _ ≤ operationCount n m * t ^ h := by
      rw [operationCount, add_mul, sum_mul]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ hb) (sum_le_sum fun y _ => ?_)
      rw [add_mul, one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) (hd y)
    _ ≤ ((2 * n) ^ (4 * m) * (2 * M) ^ 5) * ((2 * M) ^ 5) ^ h :=
      Nat.mul_le_mul (operation_count hn hm hnM hmM) (Nat.pow_le_pow_left htM _)
    _ = _ := by rw [mul_assoc, ← pow_mul, ← pow_add]

end SmoothedSDP.QE
