import SmoothedSDP.HighRecover
import SmoothedSDP.HighBoost
import SmoothedSDP.HighRestrict

/-!
# Counting one step on a fixed oriented subset

The subproblem for each pair of centers can choose its remaining
translations independently. Recovery uses only the support and size
bounds for these later moves.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix Finset Real

variable {Ω : Type} {p d q : ℕ} {W : ℕ} {R M budget P gain : ℝ}
  {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
  {e : E p} {f : E d} {base : Ω → ArrayZ p d} {x : Ω → E p} {y : Ω → E d}
  {S T : Finset Ω}

local notation "H" => rootW W

theorem boost_oriented (rp : Room p H M) (rd : Room d H M)
    (hl : Available W budget L) (hk : Available W budget K)
    (hprod : (p : ℝ) * d * M ^ 2 ≤ H) (hP : 0 ≤ P) (hsize : P * ((d : ℝ) + 1) ≤ H)
    (hr : 0 < R) (hq : 0 < q) (hpair : PairBounds base S x y R)
    (ht : T ⊆ S)
    (hg : 4 * (S.card : ℝ) * (W : ℝ) ^ ((logb W q + 18 / 100) / 2) ≤
      (T.card : ℝ) * ⌈H ^ 18 * (q : ℝ) ^ 2⌉₊)
    (ho : ∀ u ∈ T, Oriented L K H M R e f q (x u) (y u))
    (ih : ∀ U ⊆ S, ∀ L' : Submodule ℝ (E p), ∀ K' : Submodule ℝ (E d),
      Available W (budget + logb W q + 18 / 100) L' →
      Available W (budget + logb W q + 18 / 100) K' →
      Boost base U L' K' (P * H ^ 96)
        ((W : ℝ) ^ ((gain - (budget + logb W q + 18 / 100)) / 2))) :
    Boost base S L K (10 * M ^ 2 * H ^ 96 + P * H ^ 96)
      (2 * (W : ℝ) ^ ((gain - budget) / 2)) := by
  classical
  let a := fun u => unitDir L e (x u)
  let b := fun u => unitDir K f (y u)
  let k := (H ^ 14 * (q : ℝ))⁻¹
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hd : (d:ℝ) ≤ H := by linarith [rd.grid]
  obtain ⟨α,U,hu,hcard,hshift⟩ := choose_shift rd.pos rd.width T b k
  let key := fun u => (hitCenter L (a u) H q,gridCenter K (b u) k α)
  let left := fun c : E p × E d => hitNext W L q c.1
  let right := fun c : E p × E d => gridNext W K k c.2
  let J := ⌈H ^ 18 * (q : ℝ)^2⌉₊
  have hc (u) (h : u ∈ U) : HitCenter W H (q : ℝ) budget L (a u) (key u).1 :=
    hitCenter_step hl rfl rp.large hq ((ho u (hu h)).left.norm hr) (ho u (hu h)).hit
  have hb (u) (h : u ∈ U) : GridCenter W H (q : ℝ) budget K (b u) (key u).2 :=
    gridCenter_step hk rfl rd.large hq' hd (unitDir_mem _ _ _) ((ho u (hu h)).right.norm hr) α
  have hex (c : E p × E d) (j : Fin J) :
      ∃ D, c ∈ U.image key → Rounded L K H M e c.1 f c.2 q j.val D := by
    by_cases hm : c ∈ U.image key
    · obtain ⟨u,hh,rfl⟩ := mem_image.mp hm
      obtain ⟨D,hD⟩ := (ho u (hu hh)).round hl hk rfl rp rd hprod hr hq (hc u hh) (hb u hh) j
      exact ⟨D,fun _ => hD⟩
    · exact ⟨0,fun h => (hm h).elim⟩
  choose D hD using hex
  have hsub : U ⊆ S := hu.trans ht
  refine Boost.restrict ?_ (gain_combine_real hg hcard hl.1) hsub
  refine boost_step key left right D ?_ ?_
  · intro c h
    obtain ⟨u,hh,rfl⟩ := mem_image.mp h
    refine ⟨(hc u hh).sub,(hb u hh).sub,fun j => (hD _ j (mem_image_of_mem key hh)).1,?_⟩
    exact ih _ ((filter_subset _ _).trans hsub) _ _ (hc u hh).avail (hb u hh).avail
  intro u h₁ v h₂ i j X Y hX hY he
  have hcell : Grid H k (b u) (b v) (key u).2 (key v).2 :=
    gridCenter_grid (unitDir_mem _ _ _) (unitDir_mem _ _ _) (by linarith [rp.large])
      (centerWidth_pos rp.large hq') hd (hshift u h₁) (hshift v h₂)
  have hsub' : D (key u) i + X - (D (key v) j + Y) = base v - base u := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm, add_left_comm, add_assoc] using he
  have hp := hpair u (hsub h₁) v (hsub h₂)
  rw [← hsub'] at hp
  obtain ⟨hc',hg',hi⟩ := recover_cell hr rd hP hsize (ho u (hu h₁)) (ho v (hu h₂))
    (hc u h₁) (hc v h₂) (hb u h₁) (hb v h₂) hcell
    (hD _ i (mem_image_of_mem key h₁)) (hD _ j (mem_image_of_mem key h₂)) hX hY hp.1 hp.2
  exact ⟨Prod.ext hc' hg',Fin.ext hi⟩

end SmoothedSDP.Translation
