import SmoothedSDP.HighDirection
import SmoothedSDP.HighPivot
import SmoothedSDP.HighDensity
import SmoothedSDP.HighScaleBounds

/-!
# Selecting a common oriented step

The pivot lists are fixed for the two available spaces. Each individual
input determines an eligible signed pivot on each side and a least hit on
one of the sides. Select a single orientation, pivot pair and scale with
enough inputs to pay for this step.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Real Lattice
open scoped RealInnerProductSpace

variable {Ω : Type} {S : Finset Ω} {n m d ℓ N : ℕ}
variable {x : Ω → E m} {y : Ω → E d}
variable {L : Submodule ℝ (E m)} {K : Submodule ℝ (E d)} {M budget : ℝ}

local notation "W" => (2 ^ ℓ : ℕ)
local notation "H" => rootW W
local notation "R" => contactRadius n N

/-- The pivot index can be chosen before the common scale is known.
At every scale that has no earlier hit the same pivot gives a Direction. -/
private theorem candidate_directions (rp : Room m H M) (hl : Available W budget L)
    (hx : ∀ u ∈ S, budget < profile W (x u).ofLp R⁻¹) :
    ∃ e : Fin m × Bool → E m, ∀ u ∈ S, ∃ i, ∀ q : ℕ,
      (∀ j : ℕ, 0 < j → j < q → ¬ Hit L (unitDir L (e i) (x u)) H j) →
      Direction L H M R (e i) (x u) q := by
  have hr : 0 < R := pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _
  have hh : 0 ≤ H := le_trans (by norm_num) rp.large
  obtain ⟨e,he,hmax⟩ := hl.pivots (show H = (W : ℝ) ^ (1 / 100 : ℝ) from rfl) rp.pos
  refine ⟨e,?_⟩
  intro u hu
  have hproj : R⁻¹ < ‖L.starProjection (x u)‖ :=
    hl.projection (inv_nonneg.mpr hr.le) (hx u hu)
  obtain ⟨i,hi⟩ := hmax (L.starProjection (x u)) (L.starProjection_apply_mem _)
  obtain ⟨hp,hz,hb⟩ := he i
  refine ⟨i,fun q hq => ⟨hp,hz,?_,hproj.le.trans hi,hi,hq⟩⟩
  exact hb.trans (mul_le_mul_of_nonneg_right rp.pivot (pow_nonneg hh _))

/-- Restrict to a nonempty set of inputs with a common orientation,
pivots and positive scale. The gain uses the original cardinality of S. -/
theorem select_oriented (hS : S.Nonempty) (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ))
    (rp : Room m H M) (rd : Room d H M)
    (hl : Available W budget L) (hk : Available W budget K)
    (hx : ∀ u ∈ S, budget < profile W (x u).ofLp R⁻¹)
    (hy : ∀ u ∈ S, budget < profile W (y u).ofLp R⁻¹) :
    ∃ (T : Finset Ω) (e : E m) (f : E d) (q : ℕ), T.Nonempty ∧ T ⊆ S ∧ 0 < q ∧
      4 * (S.card : ℝ) * (W : ℝ) ^ ((logb W q + 18 / 100) / 2) ≤
        (T.card : ℝ) * ⌈H ^ 18 * (q : ℝ) ^ 2⌉₊ ∧
      ((∀ u ∈ T, Oriented L K H M R e f q (x u) (y u)) ∨
        (∀ u ∈ T, Oriented K L H M R f e q (y u) (x u))) := by
  obtain ⟨e,he⟩ := candidate_directions rp hl hx
  obtain ⟨f,hf⟩ := candidate_directions rd hk hy
  let P (a : Bool × (Fin m × Bool) × (Fin d × Bool)) (q : ℕ) (u : Ω) : Prop :=
    if a.1 then Oriented L K H M R (e a.2.1) (f a.2.2) q (x u) (y u)
    else Oriented K L H M R (f a.2.2) (e a.2.1) q (y u) (x u)
  have hpass : ∀ u ∈ S, ∃ i q, 0 < q ∧ P i q u := by
    intro u hu
    obtain ⟨i,hi⟩ := he u hu
    obtain ⟨j,hj⟩ := hf u hu
    obtain ⟨q,hq,hbound,hhit,hmin⟩ := least_hit (K := K) (b := unitDir K (f j) (y u))
      (unitDir_mem L (e i) (x u)) rp.grid rp.large
    have herr := scale_error hn hmN hℓ (Nat.cast_pos.mpr hq) hbound
    have hleft := hi q (fun t ht htq => (hmin t ht htq).1)
    have hright := hj q (fun t ht htq => (hmin t ht htq).2)
    rcases hhit with hhit|hhit
    · exact ⟨(true,i,j),q,hq,show Oriented L K H M R _ _ _ _ _ from
        ⟨hleft,hright,hhit,herr⟩⟩
    · exact ⟨(false,i,j),q,hq,show Oriented K L H M R _ _ _ _ _ from
        ⟨hright,hleft,hhit,herr⟩⟩
  obtain ⟨⟨b,i,j⟩,q,T,hq,hne,hsub,hT,hgain⟩ := select_pivot_letter S hS hn hm hd hw P hpass
  refine ⟨T,e i,f j,q,hne,hsub,hq,hgain,?_⟩
  cases b
  · exact Or.inr hT
  · exact Or.inl hT

end SmoothedSDP.Translation
