import SmoothedSDP.Active

/-!
# Indexing a selection of active constraints

An active set has three parts: distinguished-only domain inequalities,
the other domain inequalities and sampled rows. The enumeration depends
on these sets alone. Values of unselected rows are never needed.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

/-- The three disjoint kinds of constraint indices. -/
abbrev Tags (M N : ℕ) (I : Type) := (Fin M ⊕ Fin N) ⊕ I

variable {M N : ℕ} {I Ω : Type}
variable (s : Finset (Fin M)) (t : Finset (Fin N)) (r : Finset I)

private def selectedEquiv :
    Fin (s.card + t.card + r.card) ≃ ↥((s.disjSum t).disjSum r) :=
  (finCongr (by rw [card_disjSum, card_disjSum])).trans
    ((s.disjSum t).disjSum r).equivFin.symm

/-- Enumerate the active constraints without repetitions. -/
def select : Fin (s.card + t.card + r.card) ↪ Tags M N I :=
  (selectedEquiv s t r).toEmbedding.trans (Function.Embedding.subtype _)

theorem range_select (z : Tags M N I) :
    z ∈ Set.range (select s t r) ↔ z ∈ (s.disjSum t).disjSum r := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (selectedEquiv s t r i).property
  · intro hz
    obtain ⟨i, hi⟩ := (selectedEquiv s t r).surjective ⟨z, hz⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem range_select_left (j : Fin M) :
    Sum.inl (Sum.inl j) ∈ Set.range (select s t r) ↔ j ∈ s := by
  rw [range_select, inl_mem_disjSum, inl_mem_disjSum]

theorem range_select_right (j : Fin N) :
    Sum.inl (Sum.inr j) ∈ Set.range (select s t r) ↔ j ∈ t := by
  rw [range_select, inl_mem_disjSum, inr_mem_disjSum]

theorem range_select_row (j : I) :
    Sum.inr j ∈ Set.range (select s t r) ↔ j ∈ r := by
  rw [range_select, inr_mem_disjSum]

/-- Positions corresponding to the distinguished-only constraints. -/
theorem select_count :
    ∃ T : Finset (Fin (s.card + t.card + r.card)), T.card = s.card ∧
      ∀ i ∈ T, ∃ j, select s t r i = Sum.inl (Sum.inl j) := by
  classical
  have h (j : ↥s) : ∃ i, select s t r i = Sum.inl (Sum.inl j.val) :=
    (range_select_left s t r j.val).mpr j.property
  choose f hf using h
  have hinj : Function.Injective f := by
    intro j k hjk
    have he := congrArg (select s t r) hjk
    rw [hf, hf] at he
    exact Subtype.ext (Sum.inl_injective (Sum.inl_injective he))
  refine ⟨s.attach.image f, (card_image_of_injective _ hinj).trans card_attach, ?_⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_image.mp hi
  exact ⟨j.val, hf j⟩

/-- Attach the observed value to each selected row using the restricted
observations y only. -/
def selectData (y : ↥r → Ω) : Fin (s.card + t.card + r.card) → Tags M N (I × Ω) :=
  fun i => match h : select s t r i with
  | Sum.inl j => Sum.inl j
  | Sum.inr j => Sum.inr (j, y ⟨j, (range_select_row s t r j).mp ⟨i, h⟩⟩)

theorem selectData_comp (x : I → Ω) :
    selectData s t r (fun i => x i.val) = (Sum.map id (fun i => (i, x i))) ∘ select s t r := by
  funext i
  unfold selectData
  split <;> rename_i h <;> simp [h]

theorem selectData_forget (y : ↥r → Ω) :
    (Sum.map id Prod.fst) ∘ selectData s t r y = select s t r := by
  funext i
  simp only [Function.comp_apply, selectData]
  split <;> rename_i h <;> simp [h]

theorem selectData_injective (y : ↥r → Ω) : Function.Injective (selectData s t r y) := by
  apply Function.Injective.of_comp (f := Sum.map id Prod.fst)
  rw [selectData_forget]
  exact (select s t r).injective

end SmoothedSDP.Multi

