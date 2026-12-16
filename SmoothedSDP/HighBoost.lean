import SmoothedSDP.HighBoostBase

/-!
# Cardinality gain at a translation step

The inductive hypothesis supplies a finite set of distinct outputs for
each key. Adding a digit translation is injective on the disjoint union
of the resulting sets indexed by key and digit. The recovery argument
only needs to identify the key and digit of the current step.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Finset

variable {Ω κ : Type} [DecidableEq κ] {p d J : ℕ} {base : Ω → ArrayZ p d}
  {S : Finset Ω} {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)} {A B g : ℝ}

theorem boost_step (key : Ω → κ) (l : κ → Submodule ℝ (E p)) (k : κ → Submodule ℝ (E d))
    (D : κ → Fin J → ArrayZ p d)
    (hstep : ∀ c ∈ S.image key, l c ≤ L ∧ k c ≤ K ∧
      (∀ j, Steered L K A (D c j)) ∧
      Boost base (S.filter (fun u => key u = c)) (l c) (k c) B g)
    (hrec : ∀ u ∈ S, ∀ v ∈ S, ∀ i j X Y, Steered (l (key u)) (k (key u)) B X →
      Steered (l (key v)) (k (key v)) B Y →
      base u + (D (key u) i + X) = base v + (D (key v) j + Y) →
      key u = key v ∧ i = j) :
    Boost base S L K (A + B) ((J : ℝ) * g) := by
  classical
  have hex (c : κ) : ∃ U : Finset (ArrayZ p d), c ∈ S.image key →
      g * ((S.filter (fun u => key u = c)).card : ℝ) ≤ (U.card : ℝ) ∧
      ∀ X ∈ U, ∃ u ∈ S, key u = c ∧ Steered (l c) (k c) B (X - base u) := by
    by_cases hc : c ∈ S.image key
    · obtain ⟨U,hu,hU⟩ := (hstep c hc).2.2.2
      refine ⟨U,fun _ => ⟨hu,?_⟩⟩
      intro X hX
      obtain ⟨u,hu,hs⟩ := hU X hX
      obtain ⟨hu',he⟩ := mem_filter.mp hu
      exact ⟨u,hu',he,hs⟩
    · exact ⟨∅,fun h => (hc h).elim⟩
  choose U hU using hex
  let T : Finset (Σ _ : κ, Fin J × ArrayZ p d) :=
    (S.image key).sigma fun c => univ ×ˢ U c
  let f : (Σ _ : κ, Fin J × ArrayZ p d) → ArrayZ p d :=
    fun z => D z.1 z.2.1 + z.2.2
  have hi : Set.InjOn f T := by
    rintro ⟨c,i,X⟩ hx ⟨c',j,Y⟩ hy he
    obtain ⟨hc,hx⟩ := mem_sigma.mp hx
    obtain ⟨hc',hy⟩ := mem_sigma.mp hy
    obtain ⟨u,hu,huc,hs⟩ := (hU c hc).2 X (mem_product.mp hx).2
    obtain ⟨v,hv,hvc,hs'⟩ := (hU c' hc').2 Y (mem_product.mp hy).2
    subst c c'
    change D (key u) i + X = D (key v) j + Y at he
    obtain ⟨heq,rfl⟩ := hrec u hu v hv i j _ _ hs hs' (by
      calc
        _ = D (key u) i + X := by abel
        _ = D (key v) j + Y := he
        _ = _ := by abel)
    rw [heq] at he ⊢
    rw [add_left_cancel he]
  refine ⟨T.image f,?_,?_⟩
  · have hcard : S.card = ∑ c ∈ S.image key, (S.filter (fun u => key u = c)).card :=
      card_eq_sum_card_fiberwise (fun _ hu => mem_image_of_mem key hu)
    rw [card_image_of_injOn hi, hcard, Nat.cast_sum, mul_sum]
    unfold T
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun c hc => ?_
    rw [card_product, card_univ, Fintype.card_fin, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hU c hc).1 (Nat.cast_nonneg _)
  · intro Z hz
    obtain ⟨⟨c,j,X⟩,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hc,hx⟩ := mem_sigma.mp ht
    obtain ⟨u,hu,_,hs⟩ := (hU c hc).2 X (mem_product.mp hx).2
    obtain ⟨hl,hk,hD,_⟩ := hstep c hc
    refine ⟨u,hu,?_⟩
    change Steered L K (A + B) (D c j + X - base u)
    rw [add_sub_assoc]
    exact (hD j).add (hs.mono hl hk le_rfl)

end SmoothedSDP.Translation
