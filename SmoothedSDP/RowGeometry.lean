import SmoothedSDP.IndependentRows
import SmoothedSDP.Enclosure

/-!
# Rational row tests and polynomial compression

Each rational residual is given on the entire finite row space. Squaring
the numerator and denominator represents both tests by one polynomial
inequality per draw. This doubles each block degree. A tight inequality
always gives a passing upper test, also for an auxiliary row.
-/

noncomputable section
namespace SmoothedSDP.Multi.RowTests
open MvPolynomial

variable {Ω : Type} [Fintype Ω] (A : RowTests Ω)

/-- Descriptions are needed only at levels with fewer parameters than
rows. The parameter domain is common to every test at its level. -/
def RationalStages (M N E D C : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ A.L → A.d i < A.J →
    ∃ B : Domain (A.K i) (A.d i) M N E D C,
    ∃ f g : Fin A.J → Ω → MvPolynomial (Fin (A.d i)) ℝ,
      (∀ j z, degreeBound B.S D C (f j z)) ∧
      (∀ j z, degreeBound B.S D C (g j z)) ∧
      (∀ q j z, eval (B.coord q) (g j z) ≠ 0) ∧
      (∀ q j z, A.R i q j z = eval (B.coord q) (f j z) / eval (B.coord q) (g j z))

private def testRadius (i h : ℕ) (t : Fin (A.M + 1)) (up : Bool) : ℝ :=
  (if up then level t + buffer A.L i A.η else level t - buffer A.L i A.η) * A.ρ h

/-- The lower threshold remains nonnegative despite subtraction of
the buffer. This justifies squaring in both types of tests. -/
private theorem testRadius_nonneg {i h : ℕ} (hh : 1 ≤ h) (hl : h ≤ A.L)
    (t : Fin (A.M + 1)) (up : Bool) : 0 ≤ A.testRadius i h t up := by
  have hM : 1 ≤ (A.M : ℝ) := by exact_mod_cast A.thresholds.mesh
  have hgap := A.thresholds.gap.trans_le (one_div_le_one_div_of_le zero_lt_one hM)
  have hb : 0 ≤ buffer A.L i A.η := mul_nonneg (Nat.cast_nonneg _) A.thresholds.error
  have hb' : buffer A.L i A.η ≤ (A.L : ℝ) * A.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le A.L i) A.thresholds.error
  have ht := (level_bounds A.thresholds.mesh t).1
  apply mul_nonneg _ (A.thresholds.radius _ hh hl).le
  split <;> linarith

/-- Polynomial compression applied to all listed and auxiliary tests for
one level. Every test has its own label and independent threshold draw. -/
private theorem compressed_level {M N E D C P i : ℕ}
    (hc : PolynomialCompression)
    (B : Domain (A.K i) (A.d i) M N E (2 * D) (2 * C)) (hb : B.enclosed)
    (f g : Fin A.J → Ω → MvPolynomial (Fin (A.d i)) ℝ)
    (hf : ∀ j z, degreeBound B.S D C (f j z))
    (hg : ∀ j z, degreeBound B.S D C (g j z))
    (hden : ∀ q j z, eval (B.coord q) (g j z) ≠ 0)
    (heval : ∀ q j z, A.R i q j z = eval (B.coord q) (f j z) / eval (B.coord q) (g j z))
    (hD : 1 ≤ D) (hp : 1 ≤ P) (hn : N ≤ A.J * P)
    (hi : i ≤ A.L) (hd : A.d i ≤ A.J)
    {I : Type} [Finite I] (l : I → ℕ) (hl : Process.valid i l) :
    Compressed (A.process.test (i := i) l)
      (fun q a => A.process.up i q (A.process.label l a)) (A.d i)
      (capacity M E A.J P (2 * D) (2 * C)) := by
  let up : I ⊕ A.process.Aux i → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let r (a : I ⊕ A.process.Aux i) (z : Draw A.J A.M Ω) :=
    A.testRadius i (A.process.label l a) z.2.2 (up a)
  have hv := A.process.label_valid hl
  have hr (a z) : 0 ≤ r a z :=
    A.testRadius_nonneg (hv a).1 ((hv a).2.trans hi) _ _
  let F (a : I ⊕ A.process.Aux i) (z : Draw A.J A.M Ω) :=
    testPoly (f z.1 z.2.1) (g z.1 z.2.1) (r a z) (up a)
  have hdeg (a z) : degreeBound B.S (2 * D) (2 * C) (F a z) :=
    testPoly_degree (hf _ _) (hg _ _) _ _
  refine hc B hb hd hp hn (by omega) F hdeg _ _ ?_ ?_
  · intro q a z
    unfold F
    rw [testPoly_le _ _ _ _ _ (hr a z) (hden q _ _), ← heval]
    cases a <;> rfl
  · intro q a z ht
    have ht' := (testPoly_eq _ _ _ _ _ (hr a z) (hden q _ _)).mp ht
    rw [← heval] at ht'
    cases a with
    | inl a => exact ht'.le
    | inr a =>
      exact tight_upper A.thresholds (Nat.succ_pos a.fst.val) (a.fst.isLt.trans_le hi) q z ht'

/-- The rational stage descriptions suffice for the geometry required by
the independent-row estimate. The extra domain inequality accounts for
the compact enclosure used in the polynomial argument. -/
theorem row_geometry {M N E D C P : ℕ} (hc : PolynomialCompression)
    (h : A.RationalStages M N E D C) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hp : 1 ≤ P) (hn : N + 1 ≤ A.J * P) :
    A.process.Geometry (capacity M E A.J P (2 * D) (2 * C)) := by
  intro i hi hiL hd I _ _ l hl
  obtain ⟨B, f, g, hf, hg, hden, heval⟩ := h i hi hiL hd
  obtain ⟨B', hb, hcoord, hS⟩ := B.enlarge hD hC
  refine A.compressed_level hc B' hb f g ?_ ?_ ?_ ?_ hD hp hn hiL hd.le l hl
  · rw [hS]
    exact hf
  · rw [hS]
    exact hg
  · rw [hcoord]
    exact hden
  · rw [hcoord]
    exact heval

end SmoothedSDP.Multi.RowTests
