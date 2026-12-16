import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Real.Basic

/-!
# Polynomial representations of the tests in Lemma 10

Squaring an absolute residual and clearing the denominator by its square
works regardless of the denominator sign. It also preserves equality in a
lower test, which is needed to transfer an active auxiliary draw.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset MvPolynomial
open scoped Pointwise

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The distinguished variables indexed by S have block degree at most D.
The remaining variables have block degree at most C. -/
def degreeBound (S : Finset σ) (D C : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∀ b ∈ p.support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C

variable {S : Finset σ} {D C D' C' : ℕ} {A B : MvPolynomial σ ℝ}

theorem degreeBound.mono (ha : degreeBound S D C A) (hd : D ≤ D') (hc : C ≤ C') :
    degreeBound S D' C' A :=
  fun b hb => ⟨(ha b hb).1.trans hd, (ha b hb).2.trans hc⟩

theorem degreeBound.const (r : ℝ) :
    degreeBound S D C (MvPolynomial.C r) := by
  intro b hb
  have h : b = 0 := mem_singleton.mp (support_monomial_subset hb)
  simp [h]

theorem degreeBound.sub (ha : degreeBound S D C A) (hb : degreeBound S D C B) :
    degreeBound S D C (A - B) := by
  intro b h
  exact (mem_union.mp (MvPolynomial.support_sub σ A B h)).elim (ha b) (hb b)

theorem degreeBound.mul (ha : degreeBound S D C A) (hb : degreeBound S D' C' B) :
    degreeBound S (D + D') (C + C') (A * B) := by
  intro b h
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
  simp only [Finsupp.add_apply, sum_add_distrib]
  exact ⟨Nat.add_le_add (ha u hu).1 (hb v hv).1, Nat.add_le_add (ha u hu).2 (hb v hv).2⟩

theorem degreeBound.sq (ha : degreeBound S D C A) : degreeBound S (2 * D) (2 * C) (A ^ 2) := by
  rw [two_mul, two_mul, pow_two]
  exact ha.mul ha

theorem degreeBound.scale (ha : degreeBound S D C A) (r : ℝ) :
    degreeBound S D C (MvPolynomial.C r * A) := by
  simpa using (degreeBound.const (D := 0) (C := 0) (S := S) r).mul ha

theorem degreeBound.sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ ℝ}
    (h : ∀ i ∈ s, degreeBound S D C (p i)) :
    degreeBound S D C (∑ i ∈ s, p i) := by
  intro b hb
  obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp (MvPolynomial.support_sum hb)
  exact h i hi b hi'

/-- True selects the upper test and false selects the lower test. -/
def testPoly (A B : MvPolynomial σ ℝ) (r : ℝ) (isUpper : Bool) :=
  if isUpper then A ^ 2 - MvPolynomial.C (r ^ 2) * B ^ 2
  else MvPolynomial.C (r ^ 2) * B ^ 2 - A ^ 2

theorem testPoly_degree (hA : degreeBound S D C A) (hB : degreeBound S D C B)
    (r : ℝ) (isUpper : Bool) :
    degreeBound S (2 * D) (2 * C) (testPoly A B r isUpper) := by
  unfold testPoly
  split
  · exact hA.sq.sub (hB.sq.scale _)
  · exact (hB.sq.scale _).sub hA.sq

omit [Fintype σ] [DecidableEq σ] in
theorem testPoly_le (A B : MvPolynomial σ ℝ) (r : ℝ) (isUpper : Bool) (x : σ → ℝ)
    (hr : 0 ≤ r) (hb : eval x B ≠ 0) :
    eval x (testPoly A B r isUpper) ≤ 0 ↔
      if isUpper then |eval x A / eval x B| ≤ r else r ≤ |eval x A / eval x B| := by
  have hp : 0 < (eval x B) ^ 2 := sq_pos_of_ne_zero hb
  cases isUpper
  · simp only [testPoly, Bool.false_eq_true, if_false, map_sub, map_mul, map_pow, eval_C,
      sub_nonpos]
    rw [← sq_le_sq₀ hr (abs_nonneg _), sq_abs, div_pow, le_div_iff₀ hp]
  · simp only [testPoly, if_true, map_sub, map_mul, map_pow, eval_C, sub_nonpos]
    rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs, div_pow, div_le_iff₀ hp]

omit [Fintype σ] [DecidableEq σ] in
theorem testPoly_eq (A B : MvPolynomial σ ℝ) (r : ℝ) (isUpper : Bool) (x : σ → ℝ)
    (hr : 0 ≤ r) (hb : eval x B ≠ 0) :
    eval x (testPoly A B r isUpper) = 0 ↔ |eval x A / eval x B| = r := by
  rw [← sq_eq_sq₀ (abs_nonneg _) hr, sq_abs, div_pow, div_eq_iff (pow_ne_zero 2 hb)]
  cases isUpper
  · simp only [testPoly, Bool.false_eq_true, if_false, map_sub, map_mul, map_pow, eval_C,
      sub_eq_zero]
    exact eq_comm
  · simp only [testPoly, if_true, map_sub, map_mul, map_pow, eval_C, sub_eq_zero]

/-- Ball with squared radius r. -/
def ballPoly (σ : Type) [Fintype σ] (r : ℝ) : MvPolynomial σ ℝ :=
  (∑ i, X i ^ 2) - MvPolynomial.C r

theorem ballPoly_degree (S : Finset σ) (r : ℝ) :
    degreeBound S 2 2 (ballPoly σ r) := by
  apply degreeBound.sub _ (degreeBound.const _)
  apply degreeBound.sum
  intro i _ b hb
  rw [support_X_pow, mem_singleton] at hb
  subst b
  by_cases hi : i ∈ S <;> simp [Finsupp.single_apply, hi]

omit [DecidableEq σ] in
theorem eval_ballPoly (x : σ → ℝ) (r : ℝ) :
    eval x (ballPoly σ r) = (∑ i, x i ^ 2) - r := by
  simp [ballPoly, map_sum]

end SmoothedSDP.Multi
