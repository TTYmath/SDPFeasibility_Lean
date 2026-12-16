import SmoothedSDP.HighMove
import SmoothedSDP.HighCount

/-!
# Cardinality gain from a family of bounded translations
-/

noncomputable section
namespace SmoothedSDP.Translation
open Finset Matrix

variable {Ω : Type} {p d : ℕ}

/-- Each output has an input in S whose displacement it realizes.
Only the number of distinct outputs enters the bound. -/
def Boost (base : Ω → ArrayZ p d) (S : Finset Ω) (L : Submodule ℝ (E p))
    (K : Submodule ℝ (E d)) (bound gain : ℝ) : Prop :=
  ∃ U : Finset (ArrayZ p d), gain * S.card ≤ (U.card : ℝ) ∧
    ∀ D ∈ U, ∃ u ∈ S, Steered L K bound (D - base u)

variable {base : Ω → ArrayZ p d} {S : Finset Ω} {L L' : Submodule ℝ (E p)}
  {K K' : Submodule ℝ (E d)} {A A' g g' : ℝ}

theorem Boost.mono (h : Boost base S L K A g) (hL : L ≤ L') (hK : K ≤ K')
    (hA : A ≤ A') (hg : g' ≤ g) : Boost base S L' K' A' g' := by
  obtain ⟨U,hu,hU⟩ := h
  refine ⟨U,(mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)).trans hu,?_⟩
  intro D hD
  obtain ⟨u,hu,hs⟩ := hU D hD
  exact ⟨u,hu,hs.mono hL hK hA⟩

theorem Boost.start (hi : Function.Injective base) (S : Finset Ω)
    (L : Submodule ℝ (E p)) (K : Submodule ℝ (E d)) :
    Boost base S L K 0 1 := by
  refine ⟨S.image base,by rw [card_image_of_injective _ hi, one_mul],?_⟩
  intro D hD
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hD
  exact ⟨u,hu,by rw [sub_self]; exact Steered.zero _ _⟩

theorem Boost.swap (h : Boost base S L K A g) :
    Boost (fun u => -(base u)ᵀ) S K L A g := by
  obtain ⟨U,hu,hU⟩ := h
  let f : ArrayZ p d → ArrayZ d p := fun D => -Dᵀ
  have hi : Function.Injective f := fun _ _ he => Matrix.transpose_injective (neg_injective he)
  refine ⟨U.image f, by rw [card_image_of_injective _ hi]; exact hu, ?_⟩
  intro D hD
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hD
  obtain ⟨u,hu,hs⟩ := hU Y hY
  refine ⟨u,hu,?_⟩
  simpa only [f, transpose_sub, neg_sub, neg_sub_neg] using hs.neg_transpose

end SmoothedSDP.Translation
