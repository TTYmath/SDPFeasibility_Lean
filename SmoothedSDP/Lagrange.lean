import SmoothedSDP.Regular
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# From stationarity to a square polynomial system

The left variables are the coordinates of x and the right variables are
the multipliers. The objective and active right-hand sides enter only
through the target (u,c), so the polynomial map retains its coefficients
in the original subfield F.
-/

noncomputable section
namespace SmoothedSDP.Roots
open MvPolynomial

variable {σ τ : Type*}

/-- Evaluation after extending the coefficients to ℝ is C¹. -/
theorem aeval_contDiff [Fintype σ] (F : Subfield ℝ) (q : MvPolynomial σ F) :
    ContDiff ℝ 1 (fun x : σ → ℝ => aeval x q) := by
  simpa only [eval_map, aeval_def] using eval_contDiff (MvPolynomial.map (algebraMap F ℝ) q)

theorem system_contDiff [Fintype σ] [Fintype τ] (F : Subfield ℝ)
    (p : τ → MvPolynomial σ F) : ContDiff ℝ 1 (system F p) :=
  contDiff_pi.mpr fun i => aeval_contDiff F (p i)

/-- Taking a coordinate derivative of the evaluation function agrees
with evaluating the formal polynomial partial derivative. -/
theorem fderiv_aeval_single [Finite σ] [DecidableEq σ]
    (F : Subfield ℝ) (q : MvPolynomial σ F) (x : σ → ℝ) (j : σ) :
    fderiv ℝ (fun y : σ → ℝ => aeval y q) x (Pi.single j 1) =
      aeval x (pderiv j q) := by
  letI := Fintype.ofFinite σ
  have hd (p : MvPolynomial σ F) :=
    (aeval_contDiff F p).differentiable one_ne_zero x
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, pderiv_C, map_zero]
    rw [(hasFDerivAt_const (𝕜 := ℝ) _ x).fderiv]
    rfl
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (hd p) (hd q), add_apply, hp, hq]
  | mul_X p i hp =>
    have hX := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : σ => ℝ) i x
    have hsingle : aeval x (pderiv j (X i : MvPolynomial σ F)) =
        (Pi.single j (1 : ℝ) : σ → ℝ) i := by
      by_cases h : i = j
      · subst i
        rw [pderiv_X_self, map_one, Pi.single_eq_same]
      · rw [pderiv_X_of_ne h, map_zero, Pi.single_eq_of_ne h]
    simp only [map_mul, aeval_X, pderiv_mul, map_add, hsingle]
    rw [fderiv_fun_mul (hd p) hX.differentiableAt, hX.fderiv, add_apply, smul_apply, smul_apply,
      ContinuousLinearMap.proj_apply, hp, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (x i)]

/-- Polynomial map sending (x,μ) to the weighted sum of active gradients
and the active constraint values. -/
def lagrange [Fintype τ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F) :
    σ ⊕ τ → MvPolynomial (σ ⊕ τ) F
  | Sum.inl j => ∑ b, X (Sum.inr b) * rename Sum.inl (pderiv j (p b))
  | Sum.inr b => rename Sum.inl (p b)

theorem lagrange_inl [Fintype τ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    (x : σ → ℝ) (μ : τ → ℝ) (j : σ) :
    system F (lagrange F p) (Sum.elim x μ) (Sum.inl j) =
      ∑ b, μ b * aeval x (pderiv j (p b)) := by
  simp only [system, lagrange, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inr]
  rfl

theorem lagrange_inr [Fintype τ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    (x : σ → ℝ) (μ : τ → ℝ) (b : τ) :
    system F (lagrange F p) (Sum.elim x μ) (Sum.inr b) = system F p x b := by
  rw [system, lagrange, aeval_rename]
  rfl

/-- The real stationary point and its multipliers solve the square
polynomial system with right-hand side (u,c). -/
theorem system_lagrange [Finite σ] [DecidableEq σ] [Fintype τ]
    (F : Subfield ℝ) (p : τ → MvPolynomial σ F) {x u : σ → ℝ} {c μ : τ → ℝ}
    (hk : ∀ j, u j = ∑ b, μ b * fderiv ℝ (fun y => aeval y (p b)) x (Pi.single j 1))
    (hc : system F p x = c) :
    system F (lagrange F p) (Sum.elim x μ) = Sum.elim u c := by
  funext i
  cases i with
  | inl j =>
    rw [lagrange_inl, Sum.elim_inl, hk]
    exact Finset.sum_congr rfl fun b _ => by rw [fderiv_aeval_single]
  | inr b => rw [lagrange_inr, hc, Sum.elim_inr]

end SmoothedSDP.Roots
