import SmoothedSDP.WeakMachine
import SmoothedSDP.SolverTheorem
import SmoothedSDP.SeparateLemma
import SmoothedSDP.SeparateTheorems

/-!
# The smoothed theorem with only the exact decision algorithms as hypotheses

Both approximations are proved here for the finite binary machine model.
The two exact decision bounds are independent, one for each side.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- The approximation part of Lemma 3 on unperturbed or realized inputs. -/
theorem lemma3_approx (dual : Bool) :
    ∃ (D : T) (a : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m)
      (hX : ∀ i, (realTuple X i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      ∀ k, ∃ q : ℚ, Runs D (pair (Binary.encode A₀ b X) (Binary.unary k))
        ((denseSize A₀ b X + k) ^ a) (Binary.rational q) ∧
        |(q : ℝ) - Work.value A₀ b X hX h₀ dual| ≤ ((2 : ℝ)^k)⁻¹ :=
  lemma3_approximation weak_machine dual

set_option exponentiation.threshold 270 in
/-- One precision suffices for the approximation part of Lemma 3 on the whole grid. -/
theorem lemma3_grid_approx (dual : Bool) :
    ∃ (D : T) (a : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      ∃ q : ℚ, Runs D (pair x (Binary.unary k)) ((2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2 := by
  obtain ⟨D,a,hs⟩ := lemma3_approx dual
  refine ⟨D,267*a,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hn
  let N := gridSize A₀ b A ℓ
  have hnN : n ≤ N :=
    (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  have hN := hn.trans hnN
  obtain ⟨j,hj,hk⟩ := Schedule.precision_stage hnN hN
  refine ⟨2^j,hk,?_⟩
  intro U X x
  have he : realTuple X = perturbed (realTuple A) U := cast_perturbedRat A U
  have hx : ∀ i, (realTuple X i).IsHermitian := he.symm ▸ symmetric hA U
  obtain ⟨q,hq,her⟩ := hs A₀ b X hx h₀ hn (2^j)
  have hm : denseSize A₀ b X ≤ 4*N := perturbed_denseSize A₀ b A U
  refine ⟨q,hq.mono ?_,?_⟩
  · rw [pow_mul]
    apply Nat.pow_le_pow_left
    have h1 := Nat.le_self_pow (by decide : (266 : ℕ) ≠ 0) (2*N)
    rw [show 267 = 266+1 by decide,pow_succ]
    exact (show denseSize A₀ b X + 2^j ≤ (2*N)^266 * 3 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
  · have same {Y Z : InputTuple n m} (eq : Y = Z) (hY : ∀ i, (Y i).IsHermitian)
        (hZ : ∀ i, (Z i).IsHermitian) :
        (if dual then Sign.fD hY h₀ else Sign.fP hY (fun i => (b i : ℝ))) =
        (if dual then Sign.fD hZ h₀ else Sign.fP hZ (fun i => (b i : ℝ))) := by
      subst Z
      rfl
    rw [Work.value,same he hx (symmetric hA U)] at her
    exact her.trans hj

/-- Lemma 3 for ordinary inputs, with a unary precision request. -/
theorem lemma3_machine_of_exact (pk : PKMachine) (qe : QEMachine)
    (dual : Bool) :
    ∃ (D : T) (E : BitMachine.Machine Bool) (a K L : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m)
      (hX : ∀ i, (realTuple X i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let x := Binary.encode A₀ b X
      let M := denseSize A₀ b X
      (∀ k, ∃ q : ℚ, Runs D (pair x (Binary.unary k)) ((M + k) ^ a)
        (Binary.rational q) ∧
        |(q : ℝ) - Work.value A₀ b X hX h₀ dual| ≤ ((2 : ℝ)^k)⁻¹) ∧
      (∃ r, BitMachine.Runs E x ((2*n) ^ (K*m) * (2*M) ^ L) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) :=
  lemma3_machine_of_solvers pk qe weak_machine dual

set_option exponentiation.threshold 270 in
/-- Lemma 3 on the random grid with a common precision bound. -/
theorem lemma3_of_exact (pk : PKMachine) (qe : QEMachine)
    (dual : Bool) :
    ∃ (D : T) (E : BitMachine.Machine Bool) (a K L : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      (∃ q : ℚ, Runs D (pair x (Binary.unary k)) ((2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2) ∧
      (∃ r, BitMachine.Runs E x ((2*n) ^ (K*m) * (2*N) ^ L) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) :=
  lemma3_of_solvers pk qe weak_machine dual

/-- Theorem 1 with exact answers on every draw and polynomial mean first halting time. -/
theorem theorem1_of_exact (pk : PKMachine) (qe : QEMachine) :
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
  theorem1_of_solvers pk qe weak_machine

/-- The primal smoothed theorem uses the primal exact algorithm alone. -/
theorem theorem1_primal_of_pk (pk : PKMachine) : SmoothedDecision false :=
  theorem1_primal pk weak_machine

/-- The dual smoothed theorem uses the dual exact algorithm alone. -/
theorem theorem1_dual_of_qe (qe : QEMachine) : SmoothedDecision true :=
  theorem1_dual qe weak_machine

end SmoothedSDP
