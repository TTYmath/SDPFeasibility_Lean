import SmoothedSDP.ExactGeometryBase
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Interior critical points approaching a maximum

For each small positive δ maximize u subject to H(u,x) ≥ δ Q(x),
u below a continuous function and x in the unit cube. A positive
barrier value forces strict interiority. At the largest such u the
deformed barrier has a local maximum of zero as a function of x.
-/
noncomputable section
namespace SmoothedSDP.Exact
open Filter Topology

variable {m : ℕ}
local notation "E" => Fin m → ℝ

private theorem bigger {p : ℝ → Prop} {a : ℝ} (h : ∀ᶠ x in 𝓝 a, p x) :
    ∃ b, a < b ∧ p b := by
  have ht : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  exact (ht.and (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem strict_point {f : (E) → ℝ} (hf : Continuous f)
    {x : E} (hx : ‖x‖ ≤ 1) {a : ℝ} (ha : a < f x) :
    ∃ y : E, ‖y‖ < 1 ∧ a < f y := by
  have h : Continuous fun r : ℝ => f (r • x) := hf.comp (continuous_id.smul continuous_const)
  have h' : ∀ᶠ r : ℝ in 𝓝 1, a < f (r • x) :=
    h.continuousAt.eventually (lt_mem_nhds (by simpa using ha))
  have hp : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := lt_mem_nhds zero_lt_one
  have ht : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  obtain ⟨r,hr,hr0,hy⟩ := (ht.and ((hp.and h').filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r • x, ?_,hy⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0]
  exact (mul_le_of_le_one_right hr0.le hx).trans_lt hr

theorem tangency {f : (E) → ℝ} {H : ℝ → (E) → ℝ} {Q : (E) → ℝ}
    (hf : Continuous f) (hH : Continuous fun p : ℝ × (E) => H p.1 p.2)
    (hQ : Continuous Q) (hq : ∀ x, 0 < Q x)
    (hi : ∀ u x, ‖x‖ ≤ 1 → u ≤ f x → (0 < H u x ↔ ‖x‖ < 1 ∧ u < f x))
    {g : ℝ} (hg : IsGreatest (f '' {x | ‖x‖ ≤ 1}) g)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ u : ℝ, ∃ x : E, 0 < δ ∧ δ < r ∧ |u-g| < r ∧ H u x = δ * Q x ∧
      IsLocalMax (fun y => H u y - δ * Q y) x := by
  obtain ⟨x₀,hx₀,hg₀⟩ := hg.1
  let a := g - r/2
  obtain ⟨y,hy,hay⟩ := strict_point hf hx₀ (show a < f x₀ by unfold a; linarith)
  have hy₀ := (hi a y hy.le hay.le).mpr ⟨hy,hay⟩
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hr (div_pos hy₀ (hq y)))
  obtain ⟨hδr,hδy⟩ := lt_min_iff.mp hδ'
  let K : Set (ℝ × (E)) := (Set.Icc a g ×ˢ {x | ‖x‖ ≤ 1}) ∩
    {p | p.1 ≤ f p.2} ∩ {p | δ * Q p.2 ≤ H p.1 p.2}
  have hc : IsCompact K :=
    ((isCompact_Icc.prod (unit_compact m)).inter_right
      (isClosed_le continuous_fst (hf.comp continuous_snd))).inter_right
        (isClosed_le (continuous_const.mul (hQ.comp continuous_snd)) hH)
  have hm : (a,y) ∈ K :=
    ⟨⟨⟨⟨le_rfl, by dsimp [a]; linarith⟩,hy.le⟩,hay.le⟩, ((lt_div_iff₀ (hq y)).mp hδy).le⟩
  obtain ⟨⟨u,x⟩,⟨⟨⟨⟨hau,hug⟩,hx⟩,hux⟩,hu⟩,hmax⟩ :=
    hc.exists_isMaxOn ⟨_,hm⟩ continuous_fst.continuousOn
  change a ≤ u at hau
  change u ≤ g at hug
  change ‖x‖ ≤ 1 at hx
  change u ≤ f x at hux
  change δ * Q x ≤ H u x at hu
  have hpos := (hi u x hx hux).mp ((mul_pos hδ (hq x)).trans_le hu)
  have bound (z : E) (hz : ‖z‖ < 1) (huz : u < f z) : H u z ≤ δ * Q z := by
    by_contra! he
    have hl : Continuous (fun s => H s z) := hH.comp (continuous_id.prodMk continuous_const)
    have he' : ∀ᶠ s in 𝓝 u, δ * Q z < H s z :=
      hl.continuousAt.eventually (lt_mem_nhds he)
    obtain ⟨s,hus,hs,hz'⟩ := bigger ((gt_mem_nhds huz).and he')
    have hs' : s ≤ g := hs.le.trans (hg.2 ⟨z,hz.le,rfl⟩)
    have hsz : (s,z) ∈ K := ⟨⟨⟨⟨hau.trans hus.le,hs'⟩,hz.le⟩,hs.le⟩,hz'.le⟩
    exact (not_lt_of_ge (hmax hsz)) hus
  have he := le_antisymm (bound x hpos.1 hpos.2) hu
  refine ⟨δ,u,x,hδ,hδr,abs_lt.mpr ⟨?_,?_⟩,he,?_⟩
  · unfold a at hau
    linarith
  · linarith
  · have hn : ∀ᶠ z in 𝓝 x, ‖z‖ < 1 := continuous_norm.continuousAt.eventually
      (gt_mem_nhds hpos.1)
    have hz : ∀ᶠ z in 𝓝 x, u < f z := hf.continuousAt.eventually (lt_mem_nhds hpos.2)
    filter_upwards [hn,hz] with z h₁ h₂
    change H u z - δ * Q z ≤ H u x - δ * Q x
    rw [he,sub_self]
    exact sub_nonpos.mpr (bound z h₁ h₂)

end SmoothedSDP.Exact
