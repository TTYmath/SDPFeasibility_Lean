import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Simultaneous persistence of regular real roots

For a finite collection of regular roots of f, the implicit function
theorem gives one continuous branch at each root of f(x) = t • g(x).
Finiteness allows us to pick a common nonzero t and keep all branches
distinct. The eventual statement is stronger than existence at a single t.
-/

noncomputable section
namespace SmoothedSDP.Roots
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Continue one regular root to nearby parameter values. -/
theorem root_branch (f g : E → E) (x : E) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hx : f x = 0) (hr : (fderiv ℝ f x).IsInvertible) :
    ∃ y : ℝ → E, Tendsto y (𝓝 0) (𝓝 x) ∧ ∀ᶠ t in 𝓝 0, f (y t) = t • g (y t) := by
  let F : ℝ × E → E := fun p => f p.2 - p.1 • g p.2
  have hF : ContDiffAt ℝ 1 F (0, x) :=
    ((hf.comp contDiff_snd).sub (contDiff_fst.smul (hg.comp contDiff_snd))).contDiffAt
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hcomp : F ∘ L = f := by funext z; simp [F, L]
  have hderiv := fderiv_comp (𝕜 := ℝ) x (g := F) (f := L)
    (hF.differentiableAt one_ne_zero) L.differentiableAt
  rw [hcomp, L.fderiv] at hderiv
  have hreg : ((fderiv ℝ F (0, x)).comp L).IsInvertible := hderiv ▸ hr
  let y := hF.implicitFunction one_ne_zero hreg
  refine ⟨y, ?_, ?_⟩
  · have hcont : ContinuousAt y 0 :=
      (hF.contDiffAt_implicitFunction one_ne_zero hreg).continuousAt
    have hzero : y 0 = x := hF.implicitFunction_apply_self one_ne_zero hreg
    simpa only [hzero] using hcont.tendsto
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, y t) = F (0, x) :=
      hF.eventually_apply_implicitFunction one_ne_zero hreg
    simpa [F, hx, sub_eq_zero] using hev

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A finite family of branches with distinct limits remains pairwise
distinct in a common neighborhood of the parameter. -/
theorem eventually_distinct {α : Type*} [Finite α] (x : α → E) (hx : Function.Injective x)
    (y : α → ℝ → E) (hy : ∀ a, Tendsto (y a) (𝓝 0) (𝓝 (x a))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (fun a => y a t) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, y a t = y b t → a = b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ _ => hab
    have hne : x a - x b ≠ 0 := sub_ne_zero.mpr (mt (hx ·) hab)
    filter_upwards [((hy a).sub (hy b)).eventually_ne hne] with t ht
    exact fun heq => (ht (sub_eq_zero.mpr heq)).elim
  exact h.mono fun _ ht _ _ => ht _ _

/-- Simultaneously perturb a finite set of roots by an arbitrary C¹ map. -/
theorem persistence_eventually (f g : E → E) (S : Finset E)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hroot : ∀ x ∈ S, f x = 0) (hreg : ∀ x ∈ S, (fderiv ℝ f x).IsInvertible) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ T : Finset E, S.card = T.card ∧ ∀ x ∈ T, f x = t • g x := by
  classical
  choose y hy hsol using fun a : S =>
    root_branch f g a.val hf hg (hroot _ a.property) (hreg _ a.property)
  filter_upwards [eventually_distinct Subtype.val Subtype.val_injective y hy,
    eventually_all.mpr hsol] with t hinj hall
  refine ⟨Finset.univ.image (fun a => y a t), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hall a

/-- The monomial perturbation needed to count the regular real roots
of a square polynomial system. -/
theorem persistence {I : Type*} [Fintype I] (f : (I → ℝ) → (I → ℝ)) (D : I → ℕ)
    (S : Finset (I → ℝ)) (hf : ContDiff ℝ 1 f) (hroot : ∀ x ∈ S, f x = 0)
    (hreg : ∀ x ∈ S, (fderiv ℝ f x).IsInvertible) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ T : Finset (I → ℝ), S.card ≤ T.card ∧
      ∀ x ∈ T, ∀ i, f x i = t * (x i) ^ D i := by
  let g : (I → ℝ) → (I → ℝ) := fun x i => x i ^ D i
  have hg : ContDiff ℝ 1 g := contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).pow (D i)
  have hev := persistence_eventually f g S hf hg hroot hreg
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, T, hcard, heq⟩ := (hne.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, ht, T, hcard.le, fun x hx => congrFun (heq x hx)⟩

end SmoothedSDP.Roots
