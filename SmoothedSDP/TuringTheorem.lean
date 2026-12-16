import SmoothedSDP.Multitape
import SmoothedSDP.ExactTheorem
import SmoothedSDP.PartialDecision
import SmoothedSDP.OneRowMachine

/-!
# Polynomial bit bounds on deterministic multitape Turing machines

Time counts a simultaneous read, write and unit head movement on each
tape as one transition. The factor two in the simulation is absorbed
before taking a new polynomial bound. Both exact algorithms are still
hypotheses in their original binary interfaces.
-/

noncomputable section
namespace SmoothedSDP
namespace Multitape

variable {α : Type} {M : Machine α} {x : List Bool} {t : ℕ} {a : α}

/-- First halting time, with an arbitrary value on inputs that never halt. -/
def time (M : Machine α) (x : List Bool) : ℕ := by
  classical
  exact if h : ∃ k b, Runs M x k b then Nat.find h else 0

theorem Runs.first (e : Runs M x t a) : Runs M x (time M x) a ∧ time M x ≤ t := by
  classical
  have h : ∃ k b, Runs M x k b := ⟨t,a,e⟩
  rw [time, dif_pos h]
  obtain ⟨b,hb⟩ := Nat.find_spec h
  exact ⟨(e.unique hb).symm ▸ hb, Nat.find_min' h ⟨a,e⟩⟩

/-- Transfer correctness on every draw and the bound on the mean of the
least halting time, using the same machine on all inputs. -/
theorem transfer {Ω : Type} [Fintype Ω] {p N : ℕ} {D : BitMachine.Machine α}
    {X : Ω → List Bool} (P : Ω → α → Prop) (hN : 1 ≤ N)
    (ok : ∀ u, ∃ a, BitMachine.Runs D (X u) (BitMachine.time D (X u)) a ∧ P u a)
    (bound : mean (fun u => (BitMachine.time D (X u) : ℝ)) ≤ (2 * (N : ℝ)) ^ p) :
    (∀ u, ∃ a, Runs (compile D) (X u) (time (compile D) (X u)) a ∧ P u a) ∧
    mean (fun u => (time (compile D) (X u) : ℝ)) ≤ (2 * (N : ℝ)) ^ (p+1) := by
  constructor
  · intro u
    obtain ⟨a,ha,hu⟩ := ok u
    exact ⟨a,(simulate ha).first.1,hu⟩
  · calc
      _ ≤ 2 * mean (fun u => (BitMachine.time D (X u) : ℝ)) := by
        unfold mean
        rw [← mul_div_assoc, Finset.mul_sum]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro u _
        obtain ⟨a,ha,_⟩ := ok u
        exact_mod_cast (simulate ha).first.2
      _ ≤ 2 * (2 * (N : ℝ)) ^ p := by gcongr
      _ ≤ (2 * (N : ℝ)) ^ (p+1) := by
        rw [pow_succ']
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

open Classical in
/-- The event of an inconclusive answer on the actual Turing machine. -/
def undecided {n m : ℕ} (D : Machine (Option Bool))
    (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m) (ℓ : ℕ) :
    Finset (Perturbation n m ℓ) :=
  Finset.univ.filter fun U => ∃ t, Runs D (Binary.encode A₀ b (perturbedRat A U)) t none

end Multitape
open Uniform Tape

/-- Exact feasibility of the returned matrix, approximate optimality and
a single polynomial time bound for a deterministic multitape machine. -/
theorem weak_optimization_turing :
    ∃ (M : Multitape.Machine Unit) (d : ℕ), ∀ {I J : Type} [Fintype I] [Fintype J]
      [Nonempty I] [Nonempty J] [Code I] [Code J] (S : Weak.Slice I J) (k : ℕ), S.Valid →
        let x := pair (Binary.unary k) (slice S)
        ∃ Y : Matrix J J ℚ, Multitape.Writes M x ((x.length + 2)^d) (mat Y) ∧
          Y.map (Rat.cast : ℚ → ℝ) ∈ S.feasible ∧
          ∀ Z ∈ S.feasible, ((S.objective * Y).trace : ℝ) ≤ S.value Z + ((2 : ℝ)^k)⁻¹ := by
  obtain ⟨M,d,h⟩ := weak_optimization
  refine ⟨Multitape.compile M,d+1,?_⟩
  intro I J _ _ _ _ _ _ S k hv x
  obtain ⟨Y,hy,hs⟩ := h S k hv
  refine ⟨Y,(Multitape.simulate_word hy).mono ?_,hs⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega : 2 ≤ x.length + 2)

/-- The approximation bound of Lemma 3 without any algorithmic input. -/
theorem lemma3_approx_turing (dual : Bool) :
    ∃ (D : Multitape.Machine Unit) (a : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m)
      (hX : ∀ i, (realTuple X i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      ∀ k, ∃ q : ℚ, Multitape.Writes D (pair (Binary.encode A₀ b X) (Binary.unary k))
        (2 * (denseSize A₀ b X + k) ^ a) (Binary.rational q) ∧
        |(q : ℝ) - Work.value A₀ b X hX h₀ dual| ≤ ((2 : ℝ)^k)⁻¹ := by
  obtain ⟨D,a,h⟩ := lemma3_approx dual
  refine ⟨Multitape.compile D,a,?_⟩
  intro n m _ _ A₀ b X hX h₀ hn k
  obtain ⟨q,hq,he⟩ := h A₀ b X hX h₀ hn k
  exact ⟨q,Multitape.simulate_word hq,he⟩

set_option exponentiation.threshold 270 in
/-- A single precision request for every draw, with no solver assumptions. -/
theorem lemma3_grid_approx_turing (dual : Bool) :
    ∃ (D : Multitape.Machine Unit) (a : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      ∃ q : ℚ, Multitape.Writes D (pair x (Binary.unary k)) (2 * (2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2 := by
  obtain ⟨D,a,h⟩ := lemma3_grid_approx dual
  refine ⟨Multitape.compile D,a,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hn N
  obtain ⟨k,hk,ht⟩ := h (ℓ := ℓ) A₀ b A hA h₀ hn
  refine ⟨k,hk,?_⟩
  intro U X x
  obtain ⟨q,hq,he⟩ := ht U
  exact ⟨q,Multitape.simulate_word hq,he⟩

set_option exponentiation.threshold 270 in
/-- Both parts of Lemma 3 on the random grid with the manuscript's tolerance. -/
theorem lemma3_turing (pk : PKMachine) (qe : QEMachine)
    (dual : Bool) :
    ∃ (D : Multitape.Machine Unit) (E : Multitape.Machine Bool) (a K L : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      (∃ q : ℚ, Multitape.Writes D (pair x (Binary.unary k)) (2 * (2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2) ∧
      (∃ r, Multitape.Runs E x (2 * ((2*n) ^ (K*m) * (2*N) ^ L)) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) := by
  obtain ⟨D,E,a,K,L,h⟩ := lemma3_of_exact pk qe dual
  refine ⟨Multitape.compile D,Multitape.compile E,a,K,L,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hn N
  obtain ⟨k,hk,ht⟩ := h (ℓ := ℓ) A₀ b A hA h₀ hn
  refine ⟨k,hk,?_⟩
  intro U X x
  obtain ⟨⟨q,hq,he⟩,r,hr,hc⟩ := ht U
  exact ⟨⟨q,Multitape.simulate_word hq,he⟩,r,Multitape.simulate hr,hc⟩

/-- The two Turing machines return only correct definitive answers.
The third possible output has the indicated probability bound. -/
theorem partial_decision_turing :
    ∃ (D : Bool → Multitape.Machine (Option Bool)) (d : ℕ), 0 < d ∧
    ∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m),
      2 ≤ n → 1 ≤ m → (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian → ∀ dual : Bool,
      (let x := Binary.encode A₀ b A
       (∃ a, Multitape.Runs (D dual) x (2 * x.length ^ d) a) ∧
       ∀ t a, Multitape.Runs (D dual) x t (some a) →
         (a = true ↔ feasible (realTuple A) (A₀.map (Rat.cast : ℚ → ℝ))
           (fun i => (b i : ℝ)) dual)) ∧
      ∀ ℓ : ℕ, m < n * (n + 1) / 2 → 10000000000 ≤ m →
        100000000 * Real.logb 2 n ≤ (ℓ : ℝ) →
        prob (Multitape.undecided (D dual) A₀ b A ℓ) ≤
          ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ)) + ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ) / 10000000000) := by
  classical
  obtain ⟨D,d,hd,h⟩ := partial_decision
  refine ⟨fun s => Multitape.compile (D s),d,hd,?_⟩
  intro n m A₀ b A hn hm hA h₀ dual
  obtain ⟨⟨⟨a,ha⟩,hc⟩,hp⟩ := h A₀ b A hn hm hA h₀ dual
  refine ⟨⟨⟨a,Multitape.simulate ha⟩,?_⟩,?_⟩
  · intro t r hr
    have eq := (Multitape.simulate ha).unique hr
    exact hc _ _ (eq ▸ ha)
  · intro ℓ hdim hcut hbits
    apply le_trans _ (hp ℓ hdim hcut hbits)
    unfold prob
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro U hu
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hu).2
    have hx : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
    obtain ⟨y,hy⟩ := (h A₀ b (perturbedRat A U) hn hm (hx.symm ▸ symmetric hA U) h₀ dual).1.1
    have eq := (Multitape.simulate hy).unique ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,eq ▸ hy⟩

/-- A special case with no solver hypothesis or minimum number of randomized bits. -/
theorem theorem1_primal_one_turing :
    ∃ (D : Multitape.Machine Bool) (p : ℕ),
    ∀ {n ℓ : ℕ} [NeZero n] (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin 1 → ℚ) (A : RatTuple n 1),
      (∀ i, (realTuple A i).IsHermitian) →
      (∀ U : Perturbation n 1 ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ r, Multitape.Runs D x (Multitape.time D x) r ∧
          (r = true ↔ Sign.Primal (realTuple X) (fun i => (b i : ℝ)))) ∧
      mean (fun U : Perturbation n 1 ℓ =>
        (Multitape.time D (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  obtain ⟨D,p,h⟩ := theorem1_primal_one
  refine ⟨Multitape.compile D,p+1,?_⟩
  intro n ℓ _ A₀ b A hA
  obtain ⟨ha,hb⟩ := h (ℓ := ℓ) A₀ b A hA
  have hN : 1 ≤ gridSize A₀ b A ℓ :=
    (NeZero.pos n).trans_le (gridSize_bounds A₀ b A (NeZero.pos n) (by decide)
      (le_refl (gridSize A₀ b A ℓ))).1
  exact Multitape.transfer (X := fun U : Perturbation n 1 ℓ =>
      Binary.encode A₀ b (perturbedRat A U))
    (fun U r => r = true ↔ Sign.Primal (realTuple (perturbedRat A U)) (fun i => (b i : ℝ)))
    hN ha hb

/-- Theorem 1 on deterministic multitape Turing machines. The runtime is
the mean first halting time on the binary encoding of the realized data. -/
theorem theorem1_turing (pk : PKMachine) (qe : QEMachine) :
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
  obtain ⟨C,p,D,hC,h⟩ := theorem1_of_exact pk qe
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

/-- Exact decisions and a uniform mean first halting time bound on one side. -/
def TuringDecision (dual : Bool) : Prop :=
    ∃ (C : ℝ) (p : ℕ) (D : Multitape.Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ a, Multitape.Runs D x (Multitape.time D x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (Multitape.time D (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p

theorem turingDecision_of_smoothed {dual : Bool} (result : SmoothedDecision dual) :
    TuringDecision dual := by
  obtain ⟨C,p,D,hC,h⟩ := result
  refine ⟨C,p+1,Multitape.compile D,hC,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hdim hbits
  obtain ⟨ha,hb⟩ := h A₀ b A hA h₀ hdim hbits
  have hN : 1 ≤ gridSize A₀ b A ℓ :=
    (NeZero.pos n).trans_le (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m)
      (le_refl (gridSize A₀ b A ℓ))).1
  exact Multitape.transfer (X := fun U : Perturbation n m ℓ =>
      Binary.encode A₀ b (perturbedRat A U))
    (fun U r => r = true ↔ feasible (realTuple (perturbedRat A U))
      (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual)
    hN ha hb

/-- The primal Turing result only needs the exact linear PSD algorithm. -/
theorem theorem1_primal_turing (pk : PKMachine) : TuringDecision false :=
  turingDecision_of_smoothed (theorem1_primal_of_pk pk)

/-- The dual Turing result only needs the real polynomial decision algorithm. -/
theorem theorem1_dual_turing (qe : QEMachine) : TuringDecision true :=
  turingDecision_of_smoothed (theorem1_dual_of_qe qe)

end SmoothedSDP
