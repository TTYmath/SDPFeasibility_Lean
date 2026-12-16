import SmoothedSDP.VerifiedTheorem

/-!
# Theorem 1 with the two semidefinite feasibility problems written out

The perturbation assigns one independent digit to each unordered pair
of indices, including equal indices. The last inequality is the uniform
average over this finite product. Only the realized tuple is encoded.
-/
namespace SmoothedSDP
open Matrix Multitape

/-- Theorem 1 for the rational, unit-spaced perturbation model. The two
machines are fixed before the dimensions and data. The flag is false
for primal feasibility and true for dual feasibility. -/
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
  obtain ⟨C,p,D,hC,h⟩ := theorem1_verified
  refine ⟨C,p,D,hC,?_⟩
  intro n m ℓ A₀ b A hn hm hdim bits h₀ hA Ω Y input N dual
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  have hX : ∀ i, (realTuple A i).IsHermitian :=
    fun i => isHermitian_iff_isSymm.mpr ((hA i).map (Rat.cast : ℚ → ℝ))
  have hB : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (h₀.map (Rat.cast : ℚ → ℝ))
  obtain ⟨ha,ht⟩ := h A₀ b A hX hB hdim bits dual
  refine ⟨?_,ht⟩
  intro U B
  obtain ⟨r,hr,hc⟩ := ha U
  refine ⟨r,hr,hc.trans ?_⟩
  cases dual
  · change (∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧
      Sign.constraints B X = fun i => (b i : ℝ)) ↔ _
    simp only [funext_iff,Sign.constraints,Bool.false_eq_true,↓reduceIte]
  · rfl

end SmoothedSDP
