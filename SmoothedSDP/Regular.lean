import SmoothedSDP.Bidegree
import SmoothedSDP.Derive
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Algebraic derivations and regular values of polynomial systems

The chain rule here is purely polynomial in x. The derivation of the
field of real numbers need not be continuous. Since it annihilates the
coefficient field, its action on a polynomial value agrees with applying
the ordinary Fréchet derivative to the vector of derived coordinates.
-/

noncomputable section
namespace SmoothedSDP.Roots
open MvPolynomial

variable {σ τ : Type*}

/-- Evaluate a family of polynomials with coefficients in a real subfield. -/
def system (F : Subfield ℝ) (p : τ → MvPolynomial σ F) (x : σ → ℝ) (i : τ) : ℝ :=
  aeval x (p i)

/-- Express a subfield system as an ordinary real polynomial map. -/
theorem system_eq_eval (F : Subfield ℝ) (p : τ → MvPolynomial σ F) :
    system F p = (fun (y : σ → ℝ) i => eval y (MvPolynomial.map (algebraMap F ℝ) (p i))) := by
  funext y i
  rw [system, aeval_def, eval_map]

/-- A single polynomial has a Fréchet derivative obeying the algebraic
chain rule. This follows by polynomial induction and the Leibniz rule. -/
theorem scalar_derivation [Finite σ] (F : Subfield ℝ) (p : MvPolynomial σ F)
    (x : σ → ℝ) (d : Derivation F ℝ ℝ) :
    ∃ A : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : σ → ℝ => aeval y p) A x ∧
      A (fun i => d (x i)) = d (aeval x p) := by
  letI := Fintype.ofFinite σ
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, d.map_algebraMap]
    exact ⟨0, hasFDerivAt_const _ _, rfl⟩
  | add p q hp hq =>
    obtain ⟨A, hA, hdA⟩ := hp
    obtain ⟨B, hB, hdB⟩ := hq
    simp only [map_add]
    refine ⟨A + B, hA.add hB, ?_⟩
    rw [add_apply, hdA, hdB]
  | mul_X p i hp =>
    obtain ⟨A, hA, hdA⟩ := hp
    have hX := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : σ => ℝ) i x
    simp only [map_mul, aeval_X]
    refine ⟨_, hA.mul hX, ?_⟩
    rw [add_apply, smul_apply,
      smul_apply, ContinuousLinearMap.proj_apply, hdA, d.leibniz]

/-- The derivative applied to the vector of derivations of the coordinates. -/
theorem system_derivation [Finite σ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    (x : σ → ℝ) (d : Derivation F ℝ ℝ) :
    (fderiv ℝ (system F p) x) (fun i => d (x i)) = (fun j => d (system F p x j)) := by
  letI := Fintype.ofFinite σ
  choose A hA hd using fun j => scalar_derivation F (p j) x d
  have h : HasFDerivAt (system F p) (ContinuousLinearMap.pi A) x :=
    (hasFDerivAt_pi (φ := fun j y => aeval y (p j))).mpr hA
  rw [h.fderiv]
  exact funext hd

/-- Prescribing a derivation independently at all coordinate values of the
image suffices for the usual real derivative to be surjective. -/
theorem system_surjective [Finite σ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F) (x : σ → ℝ)
    (h : ∀ v : τ → ℝ, ∃ d : Derivation F ℝ ℝ, ∀ i, d (system F p x i) = v i) :
    Function.Surjective (fderiv ℝ (system F p) x) := by
  intro v
  obtain ⟨d, hd⟩ := h v
  exact ⟨fun i => d (x i), (system_derivation F p x d).trans (funext hd)⟩

/-- In the square case the derivative is an isomorphism. -/
theorem system_invertible [Finite σ] (F : Subfield ℝ) (p : σ → MvPolynomial σ F) (x : σ → ℝ)
    (h : ∀ v : σ → ℝ, ∃ d : Derivation F ℝ ℝ, ∀ i, d (system F p x i) = v i) :
    (fderiv ℝ (system F p) x).IsInvertible := by
  letI := Fintype.ofFinite σ
  let A := fderiv ℝ (system F p) x
  have hsurj : Function.Surjective A.toLinearMap := system_surjective F p x h
  have hinj : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr hsurj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

/-- Every algebraically independent target is a regular value, in the sense
that the derivative is onto at every preimage. -/
theorem regular_value [Finite σ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    {y : τ → ℝ} (hy : AlgebraicIndependent F y) {x : σ → ℝ} (hx : system F p x = y) :
    Function.Surjective (fderiv ℝ (system F p) x) := by
  subst y
  exact system_surjective F p x (prescribe_derivation F hy)

/-- In particular, no more independent scalar constraints can be tight
than the number of variables. -/
theorem regular_value_dim [Fintype σ] [Fintype τ] (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    {y : τ → ℝ} (hy : AlgebraicIndependent F y) {x : σ → ℝ} (hx : system F p x = y) :
    Fintype.card τ ≤ Fintype.card σ := by
  have hs := regular_value F p hy hx
  have hdim := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (system F p) x).toLinearMap) hs
  simpa only [Module.finrank_pi] using hdim

theorem regular_value_square [Finite σ] (F : Subfield ℝ) (p : σ → MvPolynomial σ F)
    {y : σ → ℝ} (hy : AlgebraicIndependent F y) {x : σ → ℝ} (hx : system F p x = y) :
    (fderiv ℝ (system F p) x).IsInvertible := by
  subst y
  exact system_invertible F p x (prescribe_derivation F hy)

/-- Subtract the target after extending coefficients to the real numbers. -/
def shiftedSystem (F : Subfield ℝ) (p : τ → MvPolynomial σ F) (y : τ → ℝ)
    (i : τ) : MvPolynomial σ ℝ :=
  MvPolynomial.map (algebraMap F ℝ) (p i) - C (y i)

theorem eval_shiftedSystem (F : Subfield ℝ) (p : τ → MvPolynomial σ F) (y : τ → ℝ) :
    (fun (x : σ → ℝ) i => eval x (shiftedSystem F p y i)) = (fun x => system F p x - y) := by
  funext x i
  simp only [shiftedSystem, map_sub, eval_C, Pi.sub_apply, system_eq_eval]

/-- An algebraically independent target allows us to count every point
of the fiber via the regular-root bound. -/
theorem regular_fiber [Finite σ] (F : Subfield ℝ) (p : σ → MvPolynomial σ F)
    {y : σ → ℝ} (hy : AlgebraicIndependent F y) :
    {x | system F p x = y} = regularRoots (shiftedSystem F p y) := by
  letI := Fintype.ofFinite σ
  ext x
  have hev : (∀ i, eval x (shiftedSystem F p y i) = 0) ↔ system F p x = y := by
    rw [← sub_eq_zero, ← show (fun i => eval x (shiftedSystem F p y i)) =
        system F p x - y from congrFun (eval_shiftedSystem F p y) x]
    exact ⟨fun h => funext h, fun h => congrFun h⟩
  simp only [regularRoots, Set.mem_setOf_eq, hev, eval_shiftedSystem, fderiv_sub_const]
  exact ⟨fun h => ⟨h, regular_value_square F p hy h⟩, And.left⟩

theorem support_shiftedSystem (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    (y : τ → ℝ) (i : τ) {b : σ →₀ ℕ} (hb : b ∈ (shiftedSystem F p y i).support) :
    b ∈ (p i).support ∨ b = 0 := by
  classical
  rcases Finset.mem_union.mp (support_sub σ _ _ hb) with hin | hin
  · exact Or.inl (support_map_subset _ _ hin)
  · rw [support_C] at hin
    split at hin
    · simp at hin
    · exact Or.inr (Finset.mem_singleton.mp hin)

/-- Count the entire fiber of a square polynomial system with two degree
bounds at any target algebraically independent over its coefficient field. -/
theorem bidegree_fiber [Fintype σ] [DecidableEq σ] (F : Subfield ℝ) (p : σ → MvPolynomial σ F)
    {y : σ → ℝ} (hy : AlgebraicIndependent F y)
    {D C : ℕ} (S : Finset σ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hs : ∀ i, ∀ b ∈ (p i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C) :
    {x | system F p x = y}.Finite ∧
      {x | system F p x = y}.ncard ≤ (3 * D)^S.card * (3 * C)^(Fintype.card σ - S.card) := by
  rw [regular_fiber F p hy]
  refine bidegree_regular_finite S hD hC ?_
  intro i b hb
  rcases support_shiftedSystem F p y i hb with h | rfl
  · exact hs i b h
  · simp

end SmoothedSDP.Roots
