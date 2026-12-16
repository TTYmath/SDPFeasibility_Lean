import SmoothedSDP.ExactDecisionProof

/-! Explicit size bounds for feasible instances, including singular SDPs. -/
noncomputable section
namespace SmoothedSDP.Exact
open Uniform Sign Matrix

theorem fixed_test (a : Instance) (hdim : a.m < a.n * (a.n + 1) / 2) (dual : Bool) :
    let S := a.n ^ a.m * a.size
    let t := ((2 : ℝ) ^ (S ^ 103))⁻¹
    let z := val (a.A.map (Rat.cast : ℚ → ℝ)) (fun i => (a.b i : ℝ)) (realTuple a.X) dual t
    (feasible (realTuple a.X) (a.A.map (Rat.cast : ℚ → ℝ))
      (fun i => (a.b i : ℝ)) dual ↔ good dual z) ∧
    (z ≠ 0 → ((2 : ℝ) ^ (S ^ 210))⁻¹ ≤ |z|) := by
  obtain ⟨P,hP,hw,he⟩ := relation dual a hdim
  simpa only [tiny_cast,testSize] using criterion dual a hP hw he

/-- Feasible data admit a solution with a bounded trace on the primal
side or a bounded sup norm on the dual side. No rank assumption is needed. -/
theorem solution_bounds {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : RatTuple n m) (hA : ∀ i, (realTuple A i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hdim : m < n * (n + 1) / 2) :
    let R := (2 : ℝ) ^ ((n^m * denseSize A₀ b A) ^ 103)
    let B := A₀.map (Rat.cast : ℚ → ℝ)
    let c := fun i => (b i : ℝ)
    (Primal (realTuple A) c ↔ ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      Y.PosSemidef ∧ constraints (realTuple A) Y = c ∧ Y.trace ≤ R) ∧
    (Dual (realTuple A) B ↔ ∃ x, (B + pencil (realTuple A) x).PosSemidef ∧ ‖x‖ ≤ R) := by
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  let a : Instance := ⟨n,m,A₀,b,A,hn,hm,hA,h₀⟩
  intro R B c
  have hr : 0 < R := by unfold R; positivity
  have ht := inv_pos.mpr hr
  constructor
  · have h : Primal (realTuple A) c ↔ val B c (realTuple A) false R⁻¹ ≤ 0 :=
      (fixed_test a hdim false).1
    simpa only [inv_mul_le_iff₀ hr,mul_one] using
      h.trans (primal_nonpos h₀ c hA ht)
  · have h : Dual (realTuple A) B ↔ 0 ≤ val B c (realTuple A) true R⁻¹ :=
      (fixed_test a hdim true).1
    simpa only [inv_mul_le_iff₀ hr,mul_one] using
      h.trans (dual_bound h₀ c hA ht)

end SmoothedSDP.Exact
