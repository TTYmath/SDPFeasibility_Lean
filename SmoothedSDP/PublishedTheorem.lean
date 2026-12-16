import SmoothedSDP.PublishedMachines

/-!
# Smoothed feasibility in binary machine time, relative to published results

The two explicit assumptions are polynomial-time rational determinant
evaluation and the existence of the three published solver procedures,
in the binary formats of UniformSolvers. No assembly, approximation
routine for f, decision implementation, simulation of the two phases,
or estimate about the sampling distribution is a further hypothesis.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- One fixed choice of the three algorithms and their common exponent. -/
def PublishedSolvers : Prop := ∃ (h : ℕ) (R : Responses h), Published R

/-- Machine form of Lemma 3 for each ordinary input. The precision is a
unary argument, and the first machine returns an actual rational word. -/
theorem lemma3_machine (det : RationalDet) (solvers : PublishedSolvers) (dual : Bool) :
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
          (fun i => (b i : ℝ)) dual)) := by
  obtain ⟨h,R,p⟩ := solvers
  obtain ⟨d,⟨I⟩⟩ := build_implementation det p
  obtain ⟨D,a,hD⟩ := build_approximation det p.faces dual
  refine ⟨D,I.back dual,a,Work.K h * d,Work.L h * d,?_⟩
  intro n m _ _ A₀ b X hX h₀ hn
  let z : Instance := ⟨n,m,A₀,b,X,hn,NeZero.pos m,hX,h₀⟩
  obtain ⟨herr,hc,ht⟩ := lemma3 R.full A₀ b X hX h₀ hn dual
  refine ⟨fun k => ⟨_,hD z k,(herr k).1⟩, ?_⟩
  have he := I.back_run A₀ b X dual hn hX h₀
  rw [Work.back_spec] at he
  have hb := Nat.pow_le_pow_left ht d
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_right_comm (Work.K h) m d] at hb
  exact ⟨_,he.mono hb,hc⟩

set_option exponentiation.threshold 270 in
/-- The manuscript's grid tolerance and cost bounds on the actual
binary approximation and decision machines. This is a uniform precision
for analysis. The final machine uses only the realized length instead. -/
theorem lemma3_published (det : RationalDet) (solvers : PublishedSolvers) (dual : Bool) :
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
          (fun i => (b i : ℝ)) dual)) := by
  obtain ⟨D,E,a,K,L,hs⟩ := lemma3_machine det solvers dual
  refine ⟨D,E,267*a,K,3*L,?_⟩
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
  obtain ⟨hap,r,hr,hc⟩ := hs A₀ b X hx h₀ hn
  obtain ⟨q,hq,her⟩ := hap (2^j)
  have hm : denseSize A₀ b X ≤ 4*N := perturbed_denseSize A₀ b A U
  refine ⟨⟨q, hq.mono ?_, ?_⟩,r,hr.mono ?_,hc⟩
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
  · refine Nat.mul_le_mul_left _ ?_
    exact size_pow (by omega) (by omega)

/-- Theorem 1. Machines and polynomial are chosen before the dimensions,
rational centers, or random bits. The mean uses the first halting times.
The two external hypotheses refer only to generic binary subroutines. -/
theorem theorem1_published (det : RationalDet) (solvers : PublishedSolvers) :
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
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  obtain ⟨h,R,p⟩ := solvers
  obtain ⟨d,⟨I⟩⟩ := build_implementation det p
  exact theorem1 I

end SmoothedSDP
