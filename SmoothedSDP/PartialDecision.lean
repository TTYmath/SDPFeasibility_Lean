import SmoothedSDP.WeakMachine
import SmoothedSDP.UniformInstance

/-!
# Unconditional polynomial-time partial decision on binary machines

Each machine receives only an ordinary encoded SDP. Every Boolean answer
is correct, and the third possible output signals an inconclusive test.
On a perturbed input this last event is contained in the union of the
short-encoding event and the small-statistic event.
-/

namespace SmoothedSDP
open BitMachine Binary Uniform Work Finset

open Classical in
/-- The event is defined by the machine output, independently of any
particular choice of running-time bound. -/
noncomputable def undecided {n m : ℕ} (D : Machine (Option Bool))
    (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m) (ℓ : ℕ) :
    Finset (Perturbation n m ℓ) :=
  univ.filter fun U => ∃ t, Runs D (encode A₀ b (perturbedRat A U)) t none

private theorem partial_front :
    ∃ (h : ℕ) (alg : Algorithms h) (D : Bool → Machine (Option Bool)) (d : ℕ), 0 < d ∧
      ∀ a : Instance, ∀ dual : Bool, Runs (D dual) a.code (a.code.length ^ d)
        (fast alg a.A a.b a.X dual) := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  obtain ⟨h, R, _, hp⟩ := Solver.faces weak_machine
  let c := Instance.context Instance.size (fun _ => le_rfl)
  have hx : Fast c (fun a => encode a.A a.b a.X) := Fast.input c
  choose M k hM using fun s => Published.front hp hx Instance.hX Instance.h₀ s
  let d := k false + k true + 1
  refine ⟨h, R.full, fun s => finish id (M s), d, Nat.succ_pos _, ?_⟩
  intro a s
  have ht : k s ≤ d := by unfold d; cases s <;> omega
  have hr := finish_runs id (hM s a)
  rw [id_eq, answer_head] at hr
  rw [Instance.code_length]
  exact hr.mono (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) a.size_ge) ht)

private theorem prob_pair {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {E S T : Finset Ω} (h : E ⊆ S ∪ T) : prob E ≤ prob S + prob T := by
  have he := (card_le_card h).trans (card_union_le _ _)
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)

/-- One finite binary machine per side and a common time exponent for all
dimensions. The grid hypotheses apply only to the probability estimate.
The algorithms used for mathematical comparison in the correctness proof
are not supplied to either machine. -/
theorem partial_decision :
    ∃ (D : Bool → Machine (Option Bool)) (d : ℕ), 0 < d ∧
    ∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m),
      2 ≤ n → 1 ≤ m → (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian → ∀ dual : Bool,
      (let x := encode A₀ b A
       (∃ a, Runs (D dual) x (x.length ^ d) a) ∧
       ∀ t a, Runs (D dual) x t (some a) →
         (a = true ↔ feasible (realTuple A) (A₀.map (Rat.cast : ℚ → ℝ))
           (fun i => (b i : ℝ)) dual)) ∧
      ∀ ℓ : ℕ, m < n * (n + 1) / 2 → 10000000000 ≤ m →
        100000000 * Real.logb 2 n ≤ (ℓ : ℝ) →
        prob (undecided (D dual) A₀ b A ℓ) ≤
          ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ)) + ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ) / 10000000000) := by
  classical
  obtain ⟨h, alg, D, d, hd, run⟩ := partial_front
  refine ⟨D, d, hd, ?_⟩
  intro n m A₀ b A hn hm hA h₀ dual
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  have ht (X : RatTuple n m) (hX : ∀ i, (realTuple X i).IsHermitian) :
      Runs (D dual) (encode A₀ b X) ((encode A₀ b X).length ^ d) (fast alg A₀ b X dual) :=
    run ⟨n, m, A₀, b, X, hn, hm, hX, h₀⟩ dual
  refine ⟨⟨⟨_, ht A hA⟩, ?_⟩, ?_⟩
  · intro t a ha
    have hc := Work.correct alg A₀ b A hA h₀ hn dual
    rw [decideSDP_eq, (ht A hA).unique ha, Option.getD_some] at hc
    exact hc
  · intro ℓ hdim hcut hbits
    have he : undecided (D dual) A₀ b A ℓ ⊆ shortDraw A₀ b A ℓ ∪
        Work.residual alg A₀ b A hA h₀ dual ℓ := by
      intro U hu
      obtain ⟨t, hr⟩ := (mem_filter.mp hu).2
      have hx : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
      have hf := (ht (perturbedRat A U) (hx.symm ▸ symmetric hA U)).unique hr
      rw [mem_union]
      by_contra! bad
      exact fallback alg A₀ b A hA h₀ dual U bad.1 bad.2 hf
    have hg := grid_width (by positivity : 0 < (n : ℝ)) hbits
    have hb := residual_tail alg A₀ b A hA h₀ dual hdim hcut hg
    rw [show -((1 / 10000000000 : ℝ) * m) = -(m : ℝ) / 10000000000 by ring] at hb
    exact (prob_pair he).trans (add_le_add (short_probability A₀ b A hn ℓ) hb)

end SmoothedSDP
