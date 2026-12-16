import SmoothedSDP.EllipsoidInvariant

/-!
# Binary sizes of rounded ellipsoid states

The state at every positive time is dyadic at the same precision.
The upper quadratic bound controls individual matrix entries even for
cuts whose unnormalized coefficients are arbitrarily large.
-/

namespace SmoothedSDP.Ellipsoid
open Matrix

def stateBits (n b : ℕ) :=
  16 * (precision n b + (height b + steps n b + 1) + 1)

variable {K : Type} [Fintype K] {b t : ℕ}

theorem Bounds.entry {s : State K} (hs : Bounds b t s) (i j : K) :
    |(s.A i j : ℝ)| ≤ upper b t := by
  classical
  have diag (i : K) : realMat s.A i i ≤ upper b t := by
    simpa only [single_dotProduct, Pi.single_eq_same, mulVec_single_one, col_apply, one_mul,
      mul_one] using hs.hi (Pi.single i 1)
  have h := hs.pd.posSemidef
  have h₁ := h.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h₂ := h.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hsym := isHermitian_iff_isSymm.mp h.isHermitian
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    single_dotProduct, mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, one_mul,
    hsym.apply i j] at h₁ h₂
  change |realMat s.A i j| ≤ upper b t
  exact abs_le.mpr ⟨by linarith only [diag i, diag j, h₁],
    by linarith only [diag i, diag j, h₂]⟩

private theorem start_bits (n b : ℕ) :
    ratBinarySize 0 ≤ stateBits n b ∧ ratBinarySize ((2 : ℚ) ^ height b) ≤ stateBits n b := by
  have hz : BoundedRational (height b) ((0 : ℚ) : ℝ) := by
    rw [Rat.cast_zero]; exact BoundedRational.zero _
  have hp : BoundedRational (height b) ((((2 : ℚ) ^ height b : ℚ)) : ℝ) := by
    refine ⟨2 ^ height b, 1, by decide, one_le_pow₀ (by decide), ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ height b)]
    · simp
  have h : 3 + 4 * (height b + 1) ≤ stateBits n b := by unfold stateBits; omega
  exact ⟨hz.bits.trans h, hp.bits.trans h⟩

theorem state_size [DecidableEq K] {g : (K → ℚ) → K → ℚ}
    (ht : t ≤ steps (Fintype.card K) b) (hs : Bounds b t (run b g t)) :
    (∀ i, ratBinarySize ((run b g t).z i) ≤ stateBits (Fintype.card K) b) ∧
    (∀ i j, ratBinarySize ((run b g t).A i j) ≤ stateBits (Fintype.card K) b) := by
  have magnitude {q : ℚ} (hq : |(q : ℝ)| ≤ 2 * upper b t) :
      |q| ≤ (2 : ℚ) ^ (height b + steps (Fintype.card K) b + 1) := by
    have he : 2 * upper b t ≤ (2 : ℝ) ^ (height b + steps (Fintype.card K) b + 1) := by
      rw [upper, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast hq.trans he
  have hcenter (i : K) := magnitude (q := (run b g t).z i) (hs.center i)
  have hmat (i j : K) := magnitude (q := (run b g t).A i j)
    ((hs.entry i j).trans (by linarith only [upper_ge b t]))
  cases t with
  | zero =>
    obtain ⟨hz,hp⟩ := start_bits (Fintype.card K) b
    refine ⟨fun _ => hz, ?_⟩
    intro i j
    simp only [run, initial, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · rw [mul_one]; exact hp
    · rw [mul_zero]; exact hz
  | succ t =>
    simp only [run, update, Matrix.of_apply] at hcenter hmat ⊢
    exact ⟨fun i => round_size (hcenter i), fun i j => round_size (hmat i j)⟩

end SmoothedSDP.Ellipsoid
