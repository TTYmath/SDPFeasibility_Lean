import SmoothedSDP.ExactDecisionProof
import SmoothedSDP.ExactAssembly
import SmoothedSDP.TuringTheorem

/-!
# Exact SDP feasibility on deterministic Turing machines

The final theorems use no solver hypotheses. The approximation part and
the exact branch both reduce to the verified weak SDP optimizer.
The exact branch uses the algebraic bound only to set its precision.
-/
noncomputable section
namespace SmoothedSDP
open Tape

/-- On arbitrary rational data in the specified dimensions the exact
branch takes n^(O(m)) times a polynomial in the binary input length. -/
theorem exact_feasibility (dual : Bool) :
    ∃ (E : Multitape.Machine Bool) (a : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m),
      (∀ i, (realTuple X i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian → 2 ≤ n → m < n * (n + 1) / 2 →
      ∃ r, Multitape.Runs E (Binary.encode A₀ b X) (2 * (n^m * denseSize A₀ b X)^a) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual) := by
  obtain ⟨E,a,h⟩ := Exact.decision dual
  refine ⟨Multitape.compile E,a,?_⟩
  intro n m _ _ A₀ b X hX h₀ hn hdim
  obtain ⟨r,hr,hs⟩ := h A₀ b X hX h₀ hn hdim
  exact ⟨r,Multitape.simulate hr,hs⟩

/-- Both parts of Lemma 3 on ordinary inputs for the dimensions of Theorem 1. -/
theorem lemma3_ordinary_verified (dual : Bool) :
    ∃ (D : Tape.T) (E : BitMachine.Machine Bool) (a K L : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m)
      (hX : ∀ i, (realTuple X i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n → m < n * (n + 1) / 2 →
      let x := Binary.encode A₀ b X
      let M := denseSize A₀ b X
      (∀ k, ∃ q : ℚ, Tape.Runs D (Tape.pair x (Binary.unary k)) ((M + k) ^ a)
        (Binary.rational q) ∧
        |(q : ℝ) - Work.value A₀ b X hX h₀ dual| ≤ ((2 : ℝ)^k)⁻¹) ∧
      (∃ r, BitMachine.Runs E x ((2*n) ^ (K*m) * (2*M) ^ L) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) :=
  Exact.lemma3_machine dual (Exact.decision dual)

set_option exponentiation.threshold 270 in
/-- Both parts of Lemma 3 on the random grid with the manuscript's tolerance. -/
theorem lemma3_verified (dual : Bool) :
    ∃ (D : Multitape.Machine Unit) (E : Multitape.Machine Bool) (a K L : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n → m < n * (n + 1) / 2 →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      (∃ q : ℚ, Multitape.Writes D (pair x (Binary.unary k)) (2 * (2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2) ∧
      (∃ r, Multitape.Runs E x (2 * ((2*n) ^ (K*m) * (2*N) ^ L)) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) := by
  obtain ⟨D,E,a,K,L,h⟩ := Exact.lemma3 dual (Exact.decision dual)
  refine ⟨Multitape.compile D,Multitape.compile E,a,K,L,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hn hdim N
  obtain ⟨k,hk,ht⟩ := h (ℓ := ℓ) A₀ b A hA h₀ hn hdim
  refine ⟨k,hk,?_⟩
  intro U X x
  obtain ⟨⟨q,hq,he⟩,r,hr,hc⟩ := ht U
  exact ⟨⟨q,Multitape.simulate_word hq,he⟩,r,Multitape.simulate hr,hc⟩

/-- Correctness and mean first halting time for binary stack machines. -/
theorem theorem1_binary :
    ∃ (C : ℝ) (p : ℕ) (D : Bool → BitMachine.Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      ∀ dual : Bool,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ a, BitMachine.Runs (D dual) x (BitMachine.time (D dual) x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (BitMachine.time (D dual) (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p :=
  Exact.assemble (Exact.decision false) (Exact.decision true)

/-- Theorem 1 on deterministic multitape Turing machines. The runtime is
the mean first halting time on the binary encoding of the realized data. -/
theorem theorem1_verified :
    ∃ (C : ℝ) (p : ℕ) (D : Bool → Multitape.Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      ∀ dual : Bool,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ a, Multitape.Runs (D dual) x (Multitape.time (D dual) x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (Multitape.time (D dual) (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  obtain ⟨C,p,D,hC,h⟩ := theorem1_binary
  refine ⟨C,p+1,fun s => Multitape.compile (D s),hC,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hdim hbits dual
  obtain ⟨ha,hb⟩ := h A₀ b A hA h₀ hdim hbits dual
  have hN : 1 ≤ gridSize A₀ b A ℓ :=
    (NeZero.pos n).trans_le (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m)
      (le_refl (gridSize A₀ b A ℓ))).1
  exact Multitape.transfer (X := fun U : Perturbation n m ℓ =>
      Binary.encode A₀ b (perturbedRat A U))
    (fun U r => r = true ↔ feasible (realTuple (perturbedRat A U))
      (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual)
    hN ha hb

/-- Primal feasibility, with an exact answer on every realization. -/
theorem theorem1_primal_verified : TuringDecision false := by
  obtain ⟨C,p,D,hC,h⟩ := theorem1_verified
  exact ⟨C,p,D false,hC,fun A b X hx ha hm hl => h A b X hx ha hm hl false⟩

/-- Dual feasibility, with an exact answer on every realization. -/
theorem theorem1_dual_verified : TuringDecision true := by
  obtain ⟨C,p,D,hC,h⟩ := theorem1_verified
  exact ⟨C,p,D true,hC,fun A b X hx ha hm hl => h A b X hx ha hm hl true⟩

end SmoothedSDP
