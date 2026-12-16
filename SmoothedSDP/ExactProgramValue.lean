import SmoothedSDP.ExactProgramMatrix
import SmoothedSDP.UniformFront
import SmoothedSDP.WeakReduce

/-!
# The fixed face and the decision threshold

The extra scalar multiplying the constant matrix is fixed at one.
The bound imposed on the objective coordinate preserves the maximum:
for each feasible vector, the least eigenvalue itself lies in the bound.
-/

noncomputable section
namespace SmoothedSDP.Exact
open Uniform Matrix Sign

section
variable {n m : ℕ} [NeZero n] [NeZero m]

theorem box_estimate {h : ℕ} (O : Weak.Oracle h)
    (B : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (Y : RatTuple n m)
    (hB : (B.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hY : ∀ i, (realTuple Y i).IsHermitian) (k : ℕ) :
    |(O.dualEst B b Y none k : ℝ) - boxVal (B.map (Rat.cast : ℚ → ℝ)) (realTuple Y)| ≤
      ((2 : ℝ) ^ k)⁻¹ := by
  obtain ⟨w, hw, herr⟩ := (O.dual B b Y hB hY none k).1
  rw [dualSlackValues_eq, faceD_cast] at hw
  suffices heq : boxVal (B.map (Rat.cast : ℚ → ℝ)) (realTuple Y) = w by
    rw [heq]
    exact herr
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨_, z, hz, hp⟩ := hw.1
    have hz₁ : z.1 = 1 := hz.2.2.2
    rw [hz₁, one_smul] at hp
    exact ⟨z.2, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
      rw [Real.norm_eq_abs]
      exact hz.2.2.1 i), hp⟩
  · rintro u ⟨x, hx, hu⟩
    let z : ℝ × (Fin m → ℝ) := (1,x)
    have hz : onDualFace none z := by
      refine ⟨zero_le_one, le_rfl, ?_, rfl⟩
      intro j
      rw [← Real.norm_eq_abs]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mp hx j
    have hsym := (hB.smul (k := z.1) (star_trivial _)).add (pencil_symm hY z.2)
    have hu' : u ≤ dualObj hY hB z := by
      apply (shift_iff hsym u).mp
      simpa only [z, one_smul] using hu
    apply hu'.trans
    apply hw.2
    refine ⟨?_, z, hz, (shift_iff hsym _).mpr le_rfl⟩
    obtain ⟨hc, _, h₀, hf⟩ := faceC_spec B b Y
    have hb := dual_box_bound hY hB hc hf h₀ z ((dual_face_iff z).mp ⟨none,hz⟩).1.le
    exact hb.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hb) (by norm_num))

end

/-- The estimate uses two more bits than the nonzero gap. -/
def verdict (dual : Bool) (q : ℚ) (k : ℕ) : Bool :=
  decide ((if dual then -q else q) < tiny (k + 1))

theorem verdict_correct (dual : Bool) {q : ℚ} {z : ℝ} {k : ℕ}
    (he : |(q : ℝ) - z| ≤ ((2 : ℝ) ^ (k + 2))⁻¹)
    (hg : z ≠ 0 → (tiny k : ℝ) ≤ |z|) :
    verdict dual q k = true ↔ good dual z := by
  have hh : ((2 : ℝ) ^ (k + 2))⁻¹ = ((2 : ℝ) ^ k)⁻¹ / 4 := by
    rw [pow_add, mul_inv]
    ring
  have ht : (tiny (k + 1) : ℝ) = ((2 : ℝ) ^ k)⁻¹ / 2 := by
    rw [show tiny (k + 1) = tolerance (k + 1) from rfl, tolerance_cast, pow_succ, mul_inv]
    ring
  have hp : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
  rw [hh, abs_le] at he
  rw [verdict, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ), ht]
  change z ≠ 0 → (tolerance k : ℝ) ≤ |z| at hg
  rw [tolerance_cast] at hg
  cases dual
  · simp only [Bool.false_eq_true, ↓reduceIte, good]
    constructor
    · intro h
      by_contra! hz
      have hgap := hg hz.ne'
      rw [abs_of_pos hz] at hgap
      linarith
    · intro h
      linarith
  · simp only [↓reduceIte, Rat.cast_neg, good]
    constructor
    · intro h
      by_contra! hz
      have hgap := hg hz.ne
      rw [abs_of_neg hz] at hgap
      linarith
    · intro h
      linarith

theorem ready_verdict {α : Type} {c : Ctx α} [Basic] [Closure] {q : α → ℚ} {k : α → ℕ}
    (dual : Bool) (hq : Q c q) (hk : N c k) :
    Fast c (fun a => [verdict dual (q a) (k a)]) := by
  cases dual
  · exact hq.lt (Q.tol hk.succ)
  · exact hq.neg.lt (Q.tol hk.succ)

end SmoothedSDP.Exact
