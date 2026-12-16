import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp

/-!
# Stationarity for a finite family of inequalities

The inactive constraints stay strict locally. Restricting to equality
on the active ones gives a local minimum there. Surjectivity rules out
a zero objective multiplier in the Lagrange multiplier theorem.
-/
noncomputable section
namespace SmoothedSDP.Roots

open Filter Finset
open scoped Topology

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Finite α]

omit [DecidableEq σ] [Finite α] in
private def objective (u : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  { toFun := fun y => u ⬝ᵥ y
    map_add' := dotProduct_add u
    map_smul' := fun c y => dotProduct_smul c u y
    cont := continuous_const.dotProduct continuous_id }

omit [DecidableEq σ] in
private theorem active_minimum {τ : Type*} (g : α → (σ → ℝ) → ℝ) (c : α → ℝ) (u x : σ → ℝ)
    (e : τ ↪ α) (hs : ∀ b, b ∈ Set.range e ↔ g b x = c b)
    (hg : ∀ b, Continuous (g b)) (hx : ∀ b, g b x ≤ c b)
    (hmin : IsLocalMinOn (fun y => u ⬝ᵥ y) {y | ∀ b, g b y ≤ c b} x) :
    IsLocalExtrOn (objective u)
      {y | (fun b : τ => g (e b) y) = (fun b : τ => g (e b) x)} x := by
  left
  apply IsMinFilter.filter_mono hmin
  apply nhdsWithin_le_of_mem
  change ∀ᶠ y in 𝓝[{y | (fun b : τ => g (e b) y) = (fun b : τ => g (e b) x)}] x,
    ∀ b, g b y ≤ c b
  apply eventually_all.mpr
  intro b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [show g (e i) y = g (e i) x from congrFun hy i]
    exact hx (e i)
  · have hlt : g b x < c b := lt_of_le_of_ne (hx b) (mt (hs b).mpr hb)
    exact (((hg b).continuousAt.eventually_lt continuousAt_const hlt).mono
      (fun _ h => h.le)).filter_mono nhdsWithin_le_nhds

/-- The active equalities use the original functions, with arbitrary right-hand
sides. The multipliers suffice for the square system in Lemma 10. -/
theorem stationary_embed {τ : Type*} [Fintype τ]
    (g : α → (σ → ℝ) → ℝ) (c : α → ℝ) (u x : σ → ℝ)
    (e : τ ↪ α) (hs : ∀ b, b ∈ Set.range e ↔ g b x = c b)
    (hg : ∀ b, ContDiff ℝ 1 (g b)) (hx : ∀ b, g b x ≤ c b)
    (hmin : IsLocalMinOn (fun y => u ⬝ᵥ y) {y | ∀ b, g b y ≤ c b} x)
    (hr : Function.Surjective (fderiv ℝ (fun y (b : τ) => g (e b) y) x)) :
    ∃ l : τ → ℝ, ∀ j, u j = ∑ b : τ, l b * fderiv ℝ (g (e b)) x (Pi.single j 1) := by
  classical
  let F := fun y (b : τ) => g (e b) y
  have he := active_minimum g c u x e hs (fun b => (hg b).continuous) hx hmin
  have hd : HasStrictFDerivAt F (fderiv ℝ F x) x := by
    have h₁ (b : τ) : DifferentiableAt ℝ (g (e b)) x :=
      (hg (e b)).differentiable one_ne_zero x
    unfold F
    rw [fderiv_pi h₁]
    exact hasStrictFDerivAt_pi.mpr fun b => (hg (e b)).hasStrictFDerivAt one_ne_zero
  obtain ⟨Λ, r, hnz, hlin⟩ := he.exists_linear_map_of_hasStrictFDerivAt hd
    (objective u).hasStrictFDerivAt
  have hr0 : r ≠ 0 := by
    intro h
    have hl : Λ = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨z, rfl⟩ := hr y
      simpa [h, F] using hlin z
    exact hnz (Prod.ext hl h)
  let basis := Pi.basisFun ℝ τ
  have hsum (v : τ → ℝ) : Λ v = ∑ b, Λ (basis b) * v b := by
    have h := congrArg Λ (basis.sum_repr v)
    simpa only [basis, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] using h.symm
  refine ⟨fun b => -Λ (basis b) / r, fun j => ?_⟩
  have h := hlin (Pi.single j 1)
  change Λ (fderiv ℝ F x (Pi.single j 1)) + r * (u ⬝ᵥ Pi.single j 1) = 0 at h
  have hd' (b : τ) : DifferentiableAt ℝ (g (e b)) x :=
    (hg (e b)).differentiable one_ne_zero x
  unfold F at h
  rw [dotProduct_single, mul_one, hsum, fderiv_pi hd'] at h
  simp only [ContinuousLinearMap.pi_apply] at h
  simp only [div_mul_eq_mul_div, neg_mul]
  simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib]
  rw [← div_eq_mul_inv, eq_div_iff hr0, mul_comm]
  exact eq_neg_of_add_eq_zero_right h

/-- The active set can also be given as a finset of the original indices. -/
theorem stationary_le (g : α → (σ → ℝ) → ℝ) (c : α → ℝ) (u x : σ → ℝ)
    (s : Finset α) (hs : ∀ b, b ∈ s ↔ g b x = c b)
    (hg : ∀ b, ContDiff ℝ 1 (g b)) (hx : ∀ b, g b x ≤ c b)
    (hmin : IsLocalMinOn (fun y => u ⬝ᵥ y) {y | ∀ b, g b y ≤ c b} x)
    (hr : Function.Surjective (fderiv ℝ (fun y (b : s) => g b.val y) x)) :
    ∃ l : s → ℝ, ∀ j, u j = ∑ b : s, l b * fderiv ℝ (g b.val) x (Pi.single j 1) := by
  let e : s ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have he : ∀ b, b ∈ Set.range e ↔ g b x = c b := by
    intro b
    rw [← hs b]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun h => ⟨⟨b, h⟩, rfl⟩⟩
  exact stationary_embed g c u x e he hg hx hmin hr

/-- Zero-right-hand-side version. -/
theorem stationary (g : α → (σ → ℝ) → ℝ) (u x : σ → ℝ)
    (s : Finset α) (hs : ∀ b, b ∈ s ↔ g b x = 0)
    (hg : ∀ b, ContDiff ℝ 1 (g b)) (hx : ∀ b, g b x ≤ 0)
    (hmin : IsLocalMinOn (fun y => u ⬝ᵥ y) {y | ∀ b, g b y ≤ 0} x)
    (hr : Function.Surjective (fderiv ℝ (fun y (b : s) => g b.val y) x)) :
    ∃ l : s → ℝ, ∀ j, u j = ∑ b : s, l b * fderiv ℝ (g b.val) x (Pi.single j 1) :=
  stationary_le g (fun _ => 0) u x s hs hg hx hmin hr

omit [DecidableEq σ] [Finite α] in
/-- The number of regular active constraints cannot exceed the dimension. -/
theorem active_card (g : α → (σ → ℝ) → ℝ) (s : Finset α) (x : σ → ℝ)
    (hr : Function.Surjective (fderiv ℝ (fun y (b : s) => g b.val y) x)) :
    s.card ≤ Fintype.card σ := by
  let T := fderiv ℝ (fun y (b : s) => g b.val y) x
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := T.toLinearMap) hr

/-- A compact feasible region has a minimizer with a stationary active set.
The regularity assumption is required only at feasible points. -/
theorem compact_stationary (g : α → (σ → ℝ) → ℝ) (c : α → ℝ) (u : σ → ℝ)
    (hg : ∀ b, ContDiff ℝ 1 (g b))
    (hne : ∃ x, ∀ b, g b x ≤ c b)
    (hcompact : IsCompact {y | ∀ b, g b y ≤ c b})
    (hreg : ∀ x, (∀ b, g b x ≤ c b) → ∀ s : Finset α, (∀ b, b ∈ s ↔ g b x = c b) →
      Function.Surjective (fderiv ℝ (fun y (b : s) => g b.val y) x)) :
    ∃ (x : σ → ℝ) (s : Finset α) (l : s → ℝ),
      (∀ b, g b x ≤ c b) ∧ IsMinOn (fun y => u ⬝ᵥ y) {y | ∀ b, g b y ≤ c b} x ∧
      (∀ b, b ∈ s ↔ g b x = c b) ∧ s.card ≤ Fintype.card σ ∧
      ∀ j, u j = ∑ b : s, l b * fderiv ℝ (g b.val) x (Pi.single j 1) := by
  classical
  letI := Fintype.ofFinite α
  obtain ⟨x, hx, hmin⟩ :=
    hcompact.exists_isMinOn hne (objective u).continuous.continuousOn
  let s := univ.filter (fun b => g b x = c b)
  have hs : ∀ b, b ∈ s ↔ g b x = c b := by simp [s]
  have hr := hreg x hx s hs
  obtain ⟨l, hl⟩ := stationary_le g c u x s hs hg hx hmin.localize hr
  exact ⟨x, s, l, hx, hmin, hs, active_card g s x hr, hl⟩

/-- If inequalities include the bounding box, compactness follows from the
box bound and continuity. The box inequalities may be active. -/
theorem box_stationary (g : α → (σ → ℝ) → ℝ) (c : α → ℝ) (u : σ → ℝ)
    (hg : ∀ b, ContDiff ℝ 1 (g b)) (hne : ∃ x, ∀ b, g b x ≤ c b)
    (r : ℝ) (hbox : ∀ x, (∀ b, g b x ≤ c b) → ‖x‖ ≤ r)
    (hreg : ∀ x, (∀ b, g b x ≤ c b) → ∀ s : Finset α, (∀ b, b ∈ s ↔ g b x = c b) →
      Function.Surjective (fderiv ℝ (fun y (b : s) => g b.val y) x)) :
    ∃ (x : σ → ℝ) (s : Finset α) (l : s → ℝ),
      (∀ b, g b x ≤ c b) ∧ IsMinOn (fun y => u ⬝ᵥ y) {y | ∀ b, g b y ≤ c b} x ∧
      (∀ b, b ∈ s ↔ g b x = c b) ∧ s.card ≤ Fintype.card σ ∧
      ∀ j, u j = ∑ b : s, l b * fderiv ℝ (g b.val) x (Pi.single j 1) := by
  apply compact_stationary g c u hg hne _ hreg
  apply (isCompact_closedBall 0 r).of_isClosed_subset
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun b => isClosed_le (hg b).continuous continuous_const
  · exact fun x hx => mem_closedBall_zero_iff.mpr (hbox x hx)


omit [Fintype σ] [DecidableEq σ] in
/-- A selected family of coordinates of F depends only on the coordinates in E.
When the derivative of F is onto, the selected family has at most |E| members. -/
theorem distinguished_card {τ : Type*} [Finite σ] [Finite τ]
    (F : (σ → ℝ) → τ → ℝ) (x : σ → ℝ)
    (T : Finset τ) (E : Finset σ)
    (hdep : ∀ i ∈ T, ∀ y z, (∀ j ∈ E, y j = z j) → F y i = F z i)
    (hd : DifferentiableAt ℝ F x)
    (hs : Function.Surjective (fderiv ℝ F x)) : T.card ≤ E.card := by
  classical
  letI := Fintype.ofFinite σ
  letI := Fintype.ofFinite τ
  let P : (τ → ℝ) →L[ℝ] (T → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val
  let Q : (σ → ℝ) →L[ℝ] (E → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val
  let U : (E → ℝ) →L[ℝ] (σ → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      if h : j ∈ E then ContinuousLinearMap.proj ⟨j,h⟩ else 0
  let D := P.comp (fderiv ℝ F x)
  have hon : Function.Surjective D := by
    intro w
    obtain ⟨z, hz⟩ := Function.Injective.surjective_comp_right
      (Subtype.val_injective (p := fun i => i ∈ T)) w
    obtain ⟨v, hv⟩ := hs z
    exact ⟨v, by rw [show D v = P (fderiv ℝ F x v) from rfl, hv]; exact hz⟩
  let G := P ∘ F
  have hg : HasFDerivAt G D x := P.hasFDerivAt.comp x hd.hasFDerivAt
  let H := fun v => x + (U.comp Q) v
  have hh : HasFDerivAt H (U.comp Q) 0 := (U.comp Q).hasFDerivAt.const_add x
  have h₁ : HasFDerivAt G D (H 0) := by simpa [H] using hg
  have h₂ := h₁.comp 0 hh
  have heq : G ∘ H = G ∘ (fun v => x + v) := by
    funext v i
    apply hdep i.val i.property
    intro j hj
    simp [H, U, Q, hj]
  rw [heq] at h₂
  have h₃ : HasFDerivAt G D (x + 0) := by simpa using hg
  have h₄ := h₃.comp 0 ((ContinuousLinearMap.id ℝ (σ → ℝ)).hasFDerivAt.const_add x)
  have hcomp : D.comp (U.comp Q) = D := h₂.unique h₄
  have hsur : Function.Surjective (D.comp U).toLinearMap := by
    intro v
    obtain ⟨w, rfl⟩ := hon v
    exact ⟨Q w, DFunLike.congr_fun hcomp w⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := (D.comp U).toLinearMap) hsur

end SmoothedSDP.Roots
