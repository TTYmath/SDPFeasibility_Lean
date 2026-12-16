import SmoothedSDP.PivotSchedule

/-!
# Counting matrix records with fixed band sizes

The count is for the actual integer basis and pivot permutation.
The real row space and band partition are then fixed as well.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Matrix
variable {n m e N A : ℕ} {W ξ β D t : ℝ}

def BandShape.classBound (b : BandShape n m) (e : ℕ) (W ξ β D : ℝ) :=
  (n : ℝ) ^ (80 * e * m + b.total) * W ^ (131 * (e : ℝ) * ξ * m) * D ^ (min m b.total) *
    ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (b.excess i)

abbrev MatrixRecord (n e : ℕ) :=
  Equiv.Perm (Fin n) × Matrix (Fin e) (Fin (triangleDim n)) ℤ

/-- The class label is a permutation and the short basis. -/
def RecordOccurs (N A : ℕ) (W ξ β D t : ℝ) (b : BandShape n m)
    (z : MatrixRecord n e) : Prop :=
  ∃ c : LabelCode e (triangleDim n), c.basis = z.2 ∧
    GoodLabels n m N A W ξ β D c ∧ (b.plan z.1).Fits N A t c

variable (d : LabelParameters n m (triangleDim n) e N A W ξ β D)
variable (b : BandShape n m)

include d in
theorem count_records (S : Finset (MatrixRecord n e))
    (h : ∀ z ∈ S, RecordOccurs N A W ξ β D t b z) :
    (S.card : ℝ) ≤ b.classBound e W ξ β D := by
  classical
  have hw := zero_lt_one.trans d.one_lt
  have hD := zero_lt_one.trans_le d.height
  let σ := fun x : ↥S => x.val.1
  let g := fun x : ↥S => x.val.2.col
  choose c hc hg hf using fun x : ↥S => h x.val x.property
  let F := fun x : ↥S => (σ x, g x)
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    have he := congrArg Prod.fst hxy
    have he' := congrArg Prod.snd hxy
    refine Prod.ext he ?_
    ext i j
    exact congrFun (congrFun he' j) i
  have hcard : (univ.image F).card = S.card := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  have horder : ((univ.image σ).card : ℝ) ≤ (n : ℝ) ^ b.total := by
    refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
    rw [Fintype.card_perm, Fintype.card_fin]
    have hn₁ : 1 ≤ n := le_trans (by decide) d.large
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_right hn₁ b.dim_le)
  let R := (n : ℝ) ^ (80 * e * m) * W ^ (131 * (e : ℝ) * ξ * m) * D ^ (min m b.total) *
    ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (b.excess i)
  have hr : 0 ≤ R := by unfold R; positivity
  rw [← hcard, show b.classBound e W ξ β D = (n : ℝ) ^ b.total * R by
    unfold BandShape.classBound R
    rw [pow_add]
    ring]
  refine image_card_of_groups univ σ F hr horder ?_
  intro T _ hT
  rcases T.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · simpa only [h0, image_empty, card_empty, Nat.cast_zero] using hr
  have hcT := b.count_order (σ x) d T c (fun y _ => hg y)
    (fun y hy => by rw [hT x hx y hy]; exact hf y)
  have hsub : T.image F ⊆ (T.image (fun x => (c x).basis.col)).image (fun q => (σ x, q)) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_, mem_image_of_mem (fun x => (c x).basis.col) hy,
      Prod.ext (hT x hx y hy) (congrArg Matrix.col (hc y))⟩
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans hcT

include d in
theorem record_catalogue (t : ℝ) :
    ∃ L : Finset (MatrixRecord n e), (L.card : ℝ) ≤ b.classBound e W ξ β D ∧
      ∀ z, z ∈ L ↔ RecordOccurs N A W ξ β D t b z := by
  classical
  let S := {z : MatrixRecord n e | RecordOccurs N A W ξ β D t b z}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨k,hk⟩ := exists_nat_gt (b.classBound e W ξ β D)
    obtain ⟨F,hF,he⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have h := count_records d b F (fun _ hx => hF hx)
    rw [he] at h
    exact hk.not_ge h
  refine ⟨hfin.toFinset, count_records d b _ (fun z hz => hfin.mem_toFinset.mp hz),
    fun z => hfin.mem_toFinset⟩

end SmoothedSDP.Lattice
