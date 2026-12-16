import SmoothedSDP.HighPolar

/-!
# A rational subspace with a covering property in a prescribed strip

When a new integer direction lies near the current subspace in both
seminorms, rounding one coefficient increases both errors additively.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Module Submodule Lattice
open scoped RealInnerProductSpace

variable {p : ℕ} {a : E p} {R S : ℝ}
abbrev coordLift {p : ℕ} := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm

def SlabCover (U : Submodule ℝ (Fin p → ℝ)) (a : E p) (R S : ℝ) : Prop :=
  ∀ x ∈ U, ∃ z : Fin p → ℤ, realVec z ∈ U ∧
    ‖coordLift x - eu z‖ ≤ R ∧ |⟪a,coordLift x - eu z⟫| ≤ S

private theorem enlarge {U : Submodule ℝ (Fin p → ℝ)} {v : Fin p → ℤ}
    {r s : ℝ} (hc : SlabCover U a r s) {x : Fin p → ℝ} (hx : x ∈ U)
    (hn : ‖eu v - coordLift x‖ ≤ R) (ha : |⟪a, eu v - coordLift x⟫| ≤ S) :
    SlabCover (U ⊔ ℝ ∙ realVec v) a (r + R) (s + S) := by
  rintro y hy
  obtain ⟨b,hb,c,hw,rfl⟩ := mem_sup.mp hy
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hw
  let m : ℤ := ⌊t⌋
  have hm : |t - m| ≤ (1:ℝ) := abs_le.mpr
    ⟨by unfold m; linarith [Int.floor_le t],by unfold m; linarith [Int.lt_floor_add_one t]⟩
  obtain ⟨z,hz,h₁,h₂⟩ := hc (b + (t - m) • x) (U.add_mem hb (U.smul_mem _ hx))
  let w := fun i => z i + m * v i
  have hw : realVec w = realVec z + (m:ℝ) • realVec v := by ext; simp [w,realVec]
  have he : coordLift (b + t • realVec v) - eu w =
      coordLift (b + (t-m) • x) - eu z + (t-m) • (eu v - coordLift x) := by
    change coordLift _ - coordLift (realVec w) = coordLift _ - coordLift (realVec z) +
      _ • (coordLift (realVec v) - _)
    rw [hw]
    simp only [map_add,map_smul,map_sub,smul_sub,sub_smul]
    abel
  refine ⟨w,hw.symm ▸ mem_sup.mpr ⟨_,hz,_,mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩,?_,?_⟩
  · rw [he]
    refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hn
  · rw [he,inner_add_right,real_inner_smul_right]
    refine (abs_add_le _ _).trans (add_le_add h₂ ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans ha

theorem slab_separate (V : Submodule ℝ (Fin p → ℝ)) (a : E p) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ U : Submodule ℝ (Fin p → ℝ), U ≤ V ∧ RationalSpan U ∧ SlabCover U a (p*R) (p*S) ∧
      ∀ v : Fin p → ℤ, realVec v ∈ V → ∀ x ∈ U, ‖eu v - coordLift x‖ ≤ R →
        |⟪a, eu v - coordLift x⟫| ≤ S → realVec v ∈ U := by
  classical
  let P (k : ℕ) := ∃ U : Submodule ℝ (Fin p → ℝ), finrank ℝ U = k ∧ U ≤ V ∧
    RationalSpan U ∧ SlabCover U a (k*R) (k*S)
  have h₀ : P 0 := by
    refine ⟨⊥,by simp,bot_le,⟨∅,by simp⟩,?_⟩
    intro x hx
    have hx' : x = 0 := by simpa using hx
    subst x
    exact ⟨0,by simp [realVec_zero],by simp [eu,realVec_zero]⟩
  obtain ⟨U,he,hl,hr,hc⟩ := Nat.findGreatest_spec (Nat.zero_le p) h₀
  have hle (L : Submodule ℝ (Fin p → ℝ)) : finrank ℝ L ≤ p := by
    simpa only [finrank_pi,Fintype.card_fin] using L.finrank_le
  rw [← he] at hc
  refine ⟨U,hl,hr,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,h₁,h₂⟩ := hc x hx
    have h : (finrank ℝ U : ℝ) ≤ p := by exact_mod_cast hle U
    exact ⟨z,hz,h₁.trans (mul_le_mul_of_nonneg_right h hR),
      h₂.trans (mul_le_mul_of_nonneg_right h hS)⟩
  intro v hv x hx hn ha
  by_contra hnot
  let L := U ⊔ ℝ ∙ realVec v
  have hlt : U < L := lt_of_le_not_ge le_sup_left fun h =>
    h ((show ℝ ∙ realVec v ≤ L from le_sup_right) (subset_span (Set.mem_singleton _))) |> hnot
  have hk := finrank_lt_finrank_of_lt hlt
  have hp : P (finrank ℝ L) := by
    refine ⟨L,rfl,sup_le hl (span_le.mpr (Set.singleton_subset_iff.mpr hv)),?_,?_⟩
    · obtain ⟨s,hs⟩ := hr
      refine ⟨insert v s,?_⟩
      unfold L
      rw [Set.image_insert_eq, span_insert, hs, sup_comm]
    intro y hy
    obtain ⟨z,hz,h₁,h₂⟩ := enlarge hc hx hn ha y hy
    have hh : (finrank ℝ U : ℝ) + 1 ≤ finrank ℝ L := by exact_mod_cast hk
    refine ⟨z,hz,h₁.trans ?_,h₂.trans ?_⟩
    · simpa [add_mul] using mul_le_mul_of_nonneg_right hh hR
    · simpa [add_mul] using mul_le_mul_of_nonneg_right hh hS
  exact hk.not_ge ((Nat.le_findGreatest (hle L) hp).trans_eq he.symm)

end SmoothedSDP.Translation
