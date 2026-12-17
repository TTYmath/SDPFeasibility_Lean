import SmoothedSDP.ExactProgramBase
import SmoothedSDP.ExactTheorem

/-!
# Combining the sign test and the exact program on the admissible dimensions

The exact program is charged only when the sign test is inconclusive.
The input to each machine is the ordinary encoding of the realized data.
-/

noncomputable section
namespace SmoothedSDP.Exact
open Uniform BitMachine

/-- The ordinary exact running time fits a fixed power of the allowance in the
averaging argument. This uses the dimension restriction only on the primal side. -/
theorem Decision.machine {h : ℕ} (R : Responses h) (hh : 1 ≤ h)
    {s : Bool} (he : Decision s) :
    ∃ (E : Machine Bool) (k : ℕ), ∀ a : Instance, a.m < a.n * (a.n + 1) / 2 →
      Runs E a.code (a.backTime R s ^ k) (Work.back R.full a.A a.b a.X s).1 := by
  obtain ⟨E,j,hr⟩ := he
  refine ⟨E,2*j,?_⟩
  intro a hd
  obtain ⟨r,hE,heq⟩ := hr a.A a.b a.X a.hX a.h₀ a.hn hd
  have hspec := (Work.exact_spec R.full a.A a.b a.X a.hn a.hm a.hX a.h₀ s).1
  have hr' : r = (Work.back R.full a.A a.b a.X s).1 := by
    rw [Work.back_spec]
    exact Bool.eq_iff_iff.mpr (heq.trans hspec.symm)
  have hexp : a.n ^ a.m ≤ a.backTime R s := by
    cases s
    · apply le_trans _ (Instance.pk_le R a hh)
      apply Nat.pow_le_pow_right (NeZero.pos _)
      have hn := a.hn
      rw [mul_add,mul_one] at hd
      exact le_min (by omega) (by nlinarith [Nat.div_mul_le_self (a.n*a.n+a.n) 2])
    · exact Instance.qe_le R a
  rw [← hr', pow_mul, sq]
  exact hE.mono (Nat.pow_le_pow_left (Nat.mul_le_mul hexp (Instance.back_le R s a)) _)

/-- Retain the cost bound on each draw of the two-stage binary machine.
Both the expectation and the tail estimate use this same construction. -/
theorem assemble_pointwise (primal : Decision false) (dual : Decision true) :
    ∃ (h d : ℕ) (alg : Algorithms h) (D : Bool → BitMachine.Machine Bool),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → ∀ (s : Bool) (U : Perturbation n m ℓ),
        let X := perturbedRat A U
        Runs (D s) (Binary.encode A₀ b X) (Work.charge alg A₀ b X s d)
          (Work.decideSDP alg A₀ b X s) := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  obtain ⟨h,R,hh,hw⟩ := Solver.faces weak_machine
  have hdec : ∀ s, Decision s := by
    intro s
    cases s
    · exact primal
    · exact dual
  choose F i hi using Published.front_machine hw
  choose E j hj using fun s => Decision.machine R hh (hdec s)
  let d := i false + i true + j false + j true + 1
  have hf (s : Bool) : i s ≤ d := by unfold d; cases s <;> omega
  have he (s : Bool) : j s ≤ d := by unfold d; cases s <;> omega
  refine ⟨h,d,R.full,fun s => compose (F s) (E s),?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hdim s U
  have hX : ∀ i, (realTuple (perturbedRat A U) i).IsHermitian := by
    have heq : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
    rw [heq]
    exact symmetric hA U
  let a : Instance := ⟨n,m,A₀,b,perturbedRat A U,order_ge_two hdim,NeZero.pos m,hX,h₀⟩
  have ha : 0 < a.size := lt_of_lt_of_le (by decide : 0 < 2) a.size_ge
  exact single_run A₀ b _ s
    ((hi s a).mono (Nat.pow_le_pow_right (ha.trans_le (Instance.front_le R s a)) (hf s)))
    ((hj s a hdim).mono (Nat.pow_le_pow_right (ha.trans_le (Instance.back_le R s a)) (he s)))

/-- The same exponent works on all inputs and for either feasibility problem. -/
theorem assemble (primal : Decision false) (dual : Decision true) :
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
  obtain ⟨h,d,alg,D,run⟩ := assemble_pointwise primal dual
  refine ⟨gridExponent (Work.K h * d), Work.totalDegree h d, D, ?_, ?_⟩
  · unfold gridExponent
    positivity
  intro n m ℓ _ _ A₀ b A hA h₀ hdim bits s
  obtain ⟨hc,ht⟩ := theorem1_charged alg A₀ b A hA h₀ hdim s d bits
  have hr := run (ℓ := ℓ) A₀ b A hA h₀ hdim s
  refine ⟨fun U => ⟨_, (hr U).first.1, hc U⟩, le_trans ?_ ht⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun U _ => Nat.cast_le.mpr (hr U).first.2


/-- Exact decision and arbitrary-precision approximation on ordinary inputs. -/
theorem lemma3_machine (dual : Bool) (back : Decision dual) :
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
          (fun i => (b i : ℝ)) dual)) := by
  obtain ⟨D,a,hd⟩ := lemma3_approx dual
  obtain ⟨E,e,he⟩ := back
  refine ⟨D,E,a,e,e,?_⟩
  intro n m _ _ A₀ b X hX h₀ hn hdim x M
  obtain ⟨r,hr,hs⟩ := he A₀ b X hX h₀ hn hdim
  refine ⟨hd A₀ b X hX h₀ hn, r, hr.mono ?_, hs⟩
  rw [mul_pow, Nat.mul_comm e m, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
    (Nat.pow_le_pow_left (show M ≤ 2 * M by omega) _)

set_option exponentiation.threshold 270 in
/-- The same precision works for all realizations in the perturbation grid. -/
theorem lemma3 (dual : Bool) (back : Decision dual) :
    ∃ (D : Tape.T) (E : BitMachine.Machine Bool) (a K L : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n → m < n * (n + 1) / 2 →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      (∃ q : ℚ, Tape.Runs D (Tape.pair x (Binary.unary k)) ((2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2) ∧
      (∃ r, BitMachine.Runs E x ((2*n) ^ (K*m) * (2*N) ^ L) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) := by
  obtain ⟨D,a,hd⟩ := lemma3_grid_approx dual
  obtain ⟨E,e,he⟩ := back
  refine ⟨D,E,a,e,2*e,?_⟩
  intro n m ℓ _ _ A₀ b A hA h₀ hn hdim N
  obtain ⟨k,hk,hq⟩ := hd (ℓ := ℓ) A₀ b A hA h₀ hn
  refine ⟨k,hk,?_⟩
  intro U X x
  have hcast : realTuple X = perturbed (realTuple A) U := cast_perturbedRat A U
  have hX : ∀ i, (realTuple X i).IsHermitian := hcast.symm ▸ symmetric hA U
  obtain ⟨r,hr,hs⟩ := he A₀ b X hX h₀ hn hdim
  refine ⟨hq U, r, hr.mono ?_, hs⟩
  have hM : denseSize A₀ b X ≤ 4 * N := perturbed_denseSize A₀ b A U
  have hN : 2 ≤ N :=
    hn.trans (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  rw [mul_pow, Nat.mul_comm e m, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
    (Nat.pow_le_pow_left (hM.trans (by nlinarith)) _)

end SmoothedSDP.Exact
