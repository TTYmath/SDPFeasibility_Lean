import SmoothedSDP.Candidates

/-!
# Conditioning on a fixed set of row indices

A candidate list can be an arbitrary function of the selected rows.
The remaining tests are evaluated under the exact finite product law.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {Ω I : Type} [Fintype Ω] [Fintype I]

def iid (w : Ω → ℝ) (x : I → Ω) : ℝ := ∏ i, w (x i)

omit [Fintype Ω] in
theorem iid_nonneg {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (x : I → Ω) :
    0 ≤ iid w x := prod_nonneg fun _ _ => hw _

theorem iid_sum (I : Type) [Fintype I] [DecidableEq I] {w : Ω → ℝ} (hw : ∑ z, w z = 1) :
    ∑ x : I → Ω, iid w x = 1 := by
  classical
  unfold iid
  rw [← Fintype.prod_sum (κ := fun _ : I => Ω) (fun _ z => w z)]
  simp [hw]

theorem mass_pos' {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (P : Ω → Prop) : 0 ≤ mass w P := by
  unfold mass
  apply sum_nonneg
  intro z _
  split
  · exact hw z
  · exact le_rfl

theorem mass_le_one' {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (P : Ω → Prop) : mass w P ≤ 1 := by
  refine le_trans ?_ hs.le
  apply sum_le_sum
  intro z _
  split
  · exact le_rfl
  · exact hw z

theorem mass_mono' {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) {P Q : Ω → Prop}
    (h : ∀ z, P z → Q z) : mass w P ≤ mass w Q := by
  apply sum_le_sum
  intro z _
  by_cases hp : P z
  · rw [if_pos hp, if_pos (h z hp)]
  · rw [if_neg hp]
    split <;> simp [hw]

theorem iid_event [DecidableEq I] (w : Ω → ℝ) (P : I → Ω → Prop) :
    mass (iid w) (fun x => ∀ i, P i (x i)) = ∏ i, mass w (P i) := by
  classical
  exact mass_joint (X := fun _ => Ω) (fun _ => w) P

/-- Integrate a joint event first over the second list of draws. -/
theorem sum_event [DecidableEq I] {A : Type} [Fintype A] [DecidableEq A]
    (w : Ω → ℝ) (P : (I ⊕ A → Ω) → Prop) :
    mass (iid w) P =
      ∑ x : I → Ω, iid w x * mass (iid w) (fun y : A → Ω => P (Sum.elim x y)) := by
  classical
  unfold mass
  rw [← (Equiv.sumArrowEquivProdArrow I A Ω).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (if P (Sum.elim x y) then iid w (Sum.elim x y) else 0) = _
  rw [mul_ite, mul_zero]
  simp only [iid, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Freeze selected coordinates and bound the total mass with a union over
at most C candidates per selected sample. The bound R may depend on the
values of the selected coordinates but never on the unexposed ones. -/
theorem expose [DecidableEq I] {K : Type} {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z)
    (s : Finset I) (P : K → I → Ω → Prop) (T : (↥s → Ω) → Finset K)
    (R : (↥s → Ω) → ℝ) {C : ℕ} (hC : ∀ y, (T y).card ≤ C)
    (hn : ∀ y, 0 ≤ R y)
    (hb : ∀ y, ∀ q ∈ T y, (∏ j, if j ∈ s then 1 else mass w (P q j)) ≤ R y) :
    mass (iid w) (fun x : I → Ω => ∃ q ∈ T (fun a => x a.val), ∀ j, P q j (x j))
      ≤ C * ∑ y, iid w y * R y := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ s) (fun _ => Ω)
  let A := fun x : I → Ω => ∃ q ∈ T (fun a => x a.val), ∀ j, P q j (x j)
  have left (y : ↥s → Ω) (z : {j // j ∉ s} → Ω) (i : ↥s) :
      e.symm (y,z) i.val = y i := by
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have right (y : ↥s → Ω) (z : {j // j ∉ s} → Ω) (i : {j // j ∉ s}) :
      e.symm (y,z) i.val = z i := by
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hprod (y : ↥s → Ω) (z : {j // j ∉ s} → Ω) :
      iid w (e.symm (y,z)) = iid w y * iid w z := by
    unfold iid
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ s)]
    congr 1
    · convert! prod_congr (s₁ := (univ : Finset ↥s)) rfl
        (fun i _ => congrArg w (left y z i)) using 1
      congr 2
      apply Subsingleton.elim
    · exact prod_congr rfl fun i _ => congrArg w (right y z i)
  change mass (iid w) A ≤ _
  unfold mass
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have key : mass (iid w) (fun z : {j // j ∉ s} → Ω => A (e.symm (y,z))) ≤ C * R y := by
    let F := fun q (z : {j // j ∉ s} → Ω) => ∀ j, P q j.val (z j)
    refine le_trans ?_ ((mass_union _ (iid_nonneg hw) (T y) F).trans ?_)
    · apply mass_mono' (iid_nonneg hw)
      intro z h
      obtain ⟨q,hq,hpass⟩ := h
      rw [show (fun a : ↥s => e.symm (y,z) a.val) = y from funext (left y z)] at hq
      exact ⟨q,hq, fun j => by rw [← right y z j]; exact hpass j.val⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hC y)) (hn y))
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro q hq
      change mass (iid w) (fun z : {j // j ∉ s} → Ω => ∀ j, P q j.val (z j)) ≤ _
      rw [iid_event]
      have hh := hb y q hq
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ s)] at hh
      have ha (i : {j // j ∉ s}) : (if i.val ∈ s then (1:ℝ) else mass w (P q i.val)) =
          mass w (P q i.val) := if_neg i.property
      simpa only [ha, if_pos (Subtype.property _), prod_const_one, one_mul] using hh
  rw [mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left key (iid_nonneg hw y))
  unfold mass
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun z _ => ?_
  rw [hprod, mul_ite, mul_zero]

end SmoothedSDP.Multi
