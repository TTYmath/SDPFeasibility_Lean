import SmoothedSDP.ExactData
import SmoothedSDP.DualSampleClear

/-! A common integer scale for all entries of an ordinary rational SDP instance. -/

namespace SmoothedSDP.Exact
open Finset

private theorem clear_family {ι : Type} [Fintype ι] (q : ι → ℚ) {M : ℕ}
    (h : (∑ i, ratBinarySize (q i)) ≤ M) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(3*M) ∧
      ∀ i, (q i).den ∣ d ∧ (dualInteger d (q i)).natAbs ≤ 2^(3*M) := by
  let d := ∏ i, (q i).den
  have hd : d ≤ 2 ^ M := by
    calc
      d ≤ ∏ i, 2 ^ ratBinarySize (q i) := by
        apply prod_le_prod'
        intro i _
        exact (Nat.lt_size_self _).le.trans
          (Nat.pow_le_pow_right (by decide) (by unfold ratBinarySize; omega))
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum]
        exact Nat.pow_le_pow_right (by decide) h
  refine ⟨d, prod_pos (fun _ _ => Rat.den_pos _),
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro i
  refine ⟨dvd_prod_of_mem (fun j => (q j).den) (mem_univ i), ?_⟩
  have hi : ratBinarySize (q i) ≤ M :=
    (single_le_sum (f := fun j => ratBinarySize (q j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans h
  have hn : (q i).num.natAbs ≤ 2 ^ M :=
    (Nat.size_le.mp (by unfold ratBinarySize at hi; omega)).le
  rw [dualInteger, Int.natAbs_mul, Int.natAbs_natCast]
  apply le_trans (Nat.mul_le_mul ((Nat.div_le_self _ _).trans hd) hn)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Clearing the full tuple, with one product of the original denominators. -/
theorem clear {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (X : RatTuple n m) :
    let M := denseSize A b X
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(3*M) ∧
      (∀ i j, (A i j).den ∣ d ∧ (dualInteger d (A i j)).natAbs ≤ 2^(3*M)) ∧
      (∀ i, (b i).den ∣ d ∧ (dualInteger d (b i)).natAbs ≤ 2^(3*M)) ∧
      (∀ l i j, (X l i j).den ∣ d ∧ (dualInteger d (X l i j)).natAbs ≤ 2^(3*M)) := by
  intro M
  let q : Fin n × Fin n ⊕ Fin m ⊕ Fin m × Fin n × Fin n → ℚ :=
    Sum.elim (fun p => A p.1 p.2) (Sum.elim b (fun p => X p.1 p.2.1 p.2.2))
  have h : (∑ i, ratBinarySize (q i)) ≤ M := by
    simp only [q, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      M, denseSize, coefficientSize]
    omega
  obtain ⟨d,hd,hD,hq⟩ := clear_family q h
  exact ⟨d,hd,hD,fun i j => hq (.inl (i,j)),fun i => hq (.inr (.inl i)),
    fun l i j => hq (.inr (.inr (l,i,j)))⟩

end SmoothedSDP.Exact
