import SmoothedSDP.VerifiedTheorem
import SmoothedSDP.RuntimeTail

/-!
# Theorem 1 for exact semidefinite feasibility

Both bounds use the first halting time on the realized binary input.
The flag is false for primal feasibility and true for dual feasibility.
-/
namespace SmoothedSDP
open Matrix Multitape

/-- Theorem 1 for both SDP questions. The machines, exponents and grid
threshold are uniform. The same polynomial bounds the mean time and
defines the exceptional running times, including all short encodings. -/
theorem theorem1_paper_with_tail :
    ∃ (c C : ℝ) (p : ℕ) (D : Bool → Multitape.Machine Bool), 0 < c ∧ 0 < C ∧
    ∀ {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
      (A : Fin m → Matrix (Fin n) (Fin n) ℚ),
      2 ≤ n → 1 ≤ m → m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      A₀.IsSymm → (∀ i, (A i).IsSymm) →
      let Ω := Fin m → Sym2 (Fin n) → Fin (2 ^ ℓ)
      let Y := fun (U : Ω) i => Matrix.of fun j k => A i j k + ((U i s(j,k)).val : ℚ)
      let input := fun U => Binary.encode A₀ b (Y U)
      let N := denseSize A₀ b A + m * n * (n + 1) / 2 * ℓ
      ∀ dual : Bool, let τ := fun U => time (D dual) (input U)
      (∀ U : Ω, let B := fun i => (Y U i).map (Rat.cast : ℚ → ℝ)
        ∃ r, Runs (D dual) (input U) (τ U) r ∧
          (r = true ↔
            if dual then
              ∃ x : Fin m → ℝ, (A₀.map (Rat.cast : ℚ → ℝ) + ∑ i, x i • B i).PosSemidef
            else
              ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧
                ∀ i, (B i * X).trace = (b i : ℝ))) ∧
      (∑ U : Ω, (τ U : ℝ)) / (Fintype.card Ω : ℝ) ≤ (2 * (N : ℝ)) ^ p ∧
      prob (Finset.univ.filter fun U => (2 * N) ^ p < τ U) ≤ (2 : ℝ) ^ (-(c * ℓ * m)) ∧
      (2 : ℝ) ^ (-(c * ℓ * m)) ≤ (n : ℝ) ^ (-(c * C * m)) := by
  obtain ⟨h,d,alg,M,run⟩ :=
    Exact.assemble_pointwise (Exact.decision false) (Exact.decision true)
  refine ⟨RuntimeTail.decay,gridExponent (Work.K h * d),Work.totalDegree h d + 1,
    fun s => Multitape.compile (M s),by unfold RuntimeTail.decay; norm_num,
    by unfold gridExponent; positivity,?_⟩
  intro n m ℓ A₀ b A hn hm hdim bits h₀ hA Ω Y input N s τ
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  have hX : ∀ i, (realTuple A i).IsHermitian :=
    fun i => isHermitian_iff_isSymm.mpr ((hA i).map (Rat.cast : ℚ → ℝ))
  have hB : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (h₀.map (Rat.cast : ℚ → ℝ))
  obtain ⟨hc,ht⟩ := theorem1_charged alg A₀ b A hX hB hdim s d bits
  have hr := run (ℓ := ℓ) A₀ b A hX hB hdim s
  have hnN := (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  have hmean : mean (fun U => (BitMachine.time (M s) (input U) : ℝ)) ≤
      (2 * (N : ℝ)) ^ Work.totalDegree h d := by
    refine le_trans ?_ ht
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun U _ => Nat.cast_le.mpr (hr U).first.2
  have ok := Multitape.transfer (X := input) (D := M s) (N := N)
    (fun U r => r = true ↔ feasible (realTuple (Y U)) (A₀.map (Rat.cast : ℚ → ℝ))
      (fun i => (b i : ℝ)) s) (by omega)
    (fun U => ⟨_, (hr U).first.1, hc U⟩) hmean
  have tail := RuntimeTail.time_tail alg A₀ b A hX hB hdim s d bits τ
    (fun U => (Multitape.simulate (hr U)).first.2)
  refine ⟨?_,ok.2,tail⟩
  intro U B
  obtain ⟨r,hrun,hans⟩ := ok.1 U
  refine ⟨r,hrun,hans.trans ?_⟩
  cases s
  · change (∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧
      Sign.constraints B X = fun i => (b i : ℝ)) ↔ _
    simp only [funext_iff,Sign.constraints,Bool.false_eq_true,↓reduceIte]
  · rfl

/-- Compatibility statement for users who only need the mean bound. -/
theorem theorem1_paper :
    ∃ (C : ℝ) (p : ℕ) (D : Bool → Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
      (A : Fin m → Matrix (Fin n) (Fin n) ℚ),
      2 ≤ n → 1 ≤ m → m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      A₀.IsSymm → (∀ i, (A i).IsSymm) →
      let Ω := Fin m → Sym2 (Fin n) → Fin (2 ^ ℓ)
      let Y := fun (U : Ω) i => Matrix.of fun j k => A i j k + ((U i s(j,k)).val : ℚ)
      let input := fun U => Binary.encode A₀ b (Y U)
      let N := denseSize A₀ b A + m * n * (n + 1) / 2 * ℓ
      ∀ dual : Bool,
      (∀ U : Ω, let B := fun i => (Y U i).map (Rat.cast : ℚ → ℝ)
        ∃ r, Runs (D dual) (input U) (time (D dual) (input U)) r ∧
          (r = true ↔
            if dual then
              ∃ x : Fin m → ℝ, (A₀.map (Rat.cast : ℚ → ℝ) + ∑ i, x i • B i).PosSemidef
            else
              ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧
                ∀ i, (B i * X).trace = (b i : ℝ))) ∧
      (∑ U : Ω, (time (D dual) (input U) : ℝ)) / (Fintype.card Ω : ℝ) ≤
        (2 * (N : ℝ)) ^ p := by
  obtain ⟨_,C,p,D,_,hC,h⟩ := theorem1_paper_with_tail
  refine ⟨C,p,D,hC,?_⟩
  intro n m ℓ A₀ b A hn hm hdim bits h₀ hA Ω Y input N dual
  obtain ⟨hc,ht,_⟩ := h (ℓ := ℓ) A₀ b A hn hm hdim bits h₀ hA dual
  exact ⟨hc,ht⟩

end SmoothedSDP
