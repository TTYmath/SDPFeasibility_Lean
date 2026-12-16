import SmoothedSDP.Conditioning

/-!
# The weighted supremum of Lemma 10

Levels and scales start at one. We include level zero as a constant boundary
value. This permits the induction without introducing a parameter at level zero.
-/
noncomputable section
namespace SmoothedSDP.Multi
open Finset

/-- Deterministic geometric input. Once the selected positions s and their
observations y are fixed, the list may not depend on any other observations.
All selected positions must pass the upper test, even when they were lower
tests in the enlarged system. -/
def Compressed {I K Ω : Type} (P U : K → I → Ω → Prop) (d C : ℕ) : Prop :=
  ∃ T : ∀ s : Finset I, (↥s → Ω) → Finset K,
    (∀ s y, (T s y).card ≤ C) ∧
    (∀ s y, ∀ q ∈ T s y, ∀ a : ↥s, U q a.val (y a)) ∧
    (∀ x : I → Ω, (∃ q, ∀ j, P q j (x j)) →
      ∃ s : Finset I, s.card ≤ d ∧ ∃ q ∈ T s (fun a => x a.val), ∀ j, P q j (x j))

/-- Hypotheses used in the probabilistic argument, separated from the
geometric candidate bound. A level may have an empty parameter space. -/
structure Process (Ω : Type) [Fintype Ω] where
  J : ℕ
  L : ℕ
  K : ℕ → Type
  d : ℕ → ℕ
  p : ℕ → ℝ
  w : Ω → ℝ
  up : ∀ i, K i → ℕ → Ω → Prop
  low : ∀ i, K i → ℕ → Ω → Prop
  rows : 1 ≤ J
  levels : 1 ≤ L
  nonneg : ∀ z, 0 ≤ w z
  total : ∑ z, w z = 1
  start : p 0 = 1
  prob : ∀ h, 1 ≤ h → h ≤ L → 0 < p h ∧ p h ≤ 1 / 2
  decreasing : ∀ i, i + 1 ≤ L → p (i + 1) ≤ p i
  mesh : ∀ i, i ≤ L → ∀ q : K i, ∀ h, 1 ≤ h → h ≤ i →
    mass w (up i q h) ≤ 1 - mass w (low i q h) + p h
  move : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ q : K (i + 1), ∃ q' : K i,
    (∀ h, 1 ≤ h → h ≤ i + 1 → ∀ z, up (i + 1) q h z → up i q' (min h i) z) ∧
    (∀ h, 1 ≤ h → h ≤ i → mass w (low (i + 1) q h) ≤ mass w (low i q' h))

namespace Process
variable {Ω I : Type} [Fintype Ω] (D : Process Ω)

def M (h : ℕ) := ⌈2 * (D.J : ℝ) / D.p h⌉₊

abbrev Aux (i : ℕ) := Σ h : Fin i, Fin (i * D.M (h.val + 1))

def label {i : ℕ} (l : I → ℕ) : I ⊕ D.Aux i → ℕ :=
  Sum.elim l fun a => a.fst.val + 1

def test {i : ℕ} (l : I → ℕ) (q : D.K i) : I ⊕ D.Aux i → Ω → Prop :=
  Sum.elim (fun a => D.up i q (l a)) fun a => D.low i q (a.fst.val + 1)

def valid {I : Type} (i : ℕ) (l : I → ℕ) : Prop := ∀ a, 1 ≤ l a ∧ l a ≤ i

/-- Only levels with fewer parameters than rows need a candidate construction. -/
def Geometry (C : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ D.L → D.d i < D.J → ∀ (I : Type) [Fintype I],
    Fintype.card I ≤ D.J → ∀ l : I → ℕ, valid i l →
      Compressed (D.test (i := i) l) (fun q a => D.up i q (D.label l a)) (D.d i) C

def weight (i : ℕ) (q : D.K i) : ℝ :=
  ∏ h ∈ range i, mass D.w (D.low i q (h + 1)) ^ (i * D.M (h + 1))

def rewards (i : ℕ) (l : I → ℕ) (x : I → Ω) : Set ℝ :=
  insert 0 {v | ∃ q : D.K i, (∀ a, D.up i q (l a) (x a)) ∧ v = D.weight i q}

def value (i : ℕ) (l : I → ℕ) (x : I → Ω) : ℝ :=
  if i = 0 then 1 else sSup (D.rewards i l x)

theorem prob_pos {i : ℕ} (hi : i ≤ D.L) : 0 < D.p i := by
  rcases i with _ | i
  · rw [D.start]; norm_num
  · exact (D.prob _ (by omega) hi).1

theorem label_valid {i : ℕ} {l : I → ℕ} (hl : valid i l) :
    valid i (D.label (i := i) l) := by
  rintro (a | ⟨a,b⟩)
  · exact hl a
  · exact ⟨Nat.succ_pos _, a.isLt⟩

theorem weight_upper (i : ℕ) (q : D.K i) : D.weight i q ≤ 1 := by
  apply prod_le_one
  · exact fun h _ => pow_nonneg (mass_pos' D.nonneg _) _
  · exact fun h _ => pow_le_one₀ (mass_pos' D.nonneg _) (mass_le_one' D.nonneg D.total _)

theorem bounded (i : ℕ) (l : I → ℕ) (x : I → Ω) : BddAbove (D.rewards i l x) := by
  refine ⟨1, ?_⟩
  rintro _ (rfl | ⟨q, _, rfl⟩)
  · exact zero_le_one
  · exact D.weight_upper _ _

theorem value_nonneg (i : ℕ) (l : I → ℕ) (x : I → Ω) : 0 ≤ D.value i l x := by
  unfold value
  split
  · exact zero_le_one
  · exact le_csSup (D.bounded i l x) (Set.mem_insert _ _)

theorem reward_le {i : ℕ} {l : I → ℕ} {x : I → Ω}
    (q : D.K i) (hq : ∀ a, D.up i q (l a) (x a)) : D.weight i q ≤ D.value i l x := by
  unfold value
  split
  · exact D.weight_upper _ _
  · exact le_csSup (D.bounded i l x) (Or.inr ⟨q,hq,rfl⟩)

theorem value_le {i : ℕ} (hi : 1 ≤ i) {l : I → ℕ} {x : I → Ω} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ q, (∀ a, D.up i q (l a) (x a)) → D.weight i q ≤ r) : D.value i l x ≤ r := by
  rw [value, if_neg (by omega)]
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  rintro _ (rfl | ⟨q,hq,rfl⟩)
  · exact hr
  · exact h q hq

/-- Each selected observation passes the upper test. Transfer consumes one
copy of M per scale and discards the finest scale in the coarser weight. -/
theorem move_weight {i : ℕ} (hi : i + 1 ≤ D.L) {l : I → ℕ}
    (hl : valid (i + 1) l) {x : I → Ω} (q : D.K (i + 1))
    (hq : ∀ a, D.up (i + 1) q (l a) (x a)) :
    (∏ h ∈ range (i + 1), mass D.w (D.low (i + 1) q (h + 1)) ^ (i * D.M (h + 1))) ≤
      D.value i (fun a => min (l a) i) x := by
  by_cases h0 : i = 0
  · simp [h0, value]
  obtain ⟨q',ht,hb⟩ := D.move i (by omega) hi q
  refine le_trans ?_ (D.reward_le q' (fun a => ht _ (hl a).1 (hl a).2 _ (hq a)))
  rw [prod_range_succ]
  refine le_trans (mul_le_of_le_one_right
    (prod_nonneg fun _ _ => pow_nonneg (mass_pos' D.nonneg _) _)
    (pow_le_one₀ (mass_pos' D.nonneg _) (mass_le_one' D.nonneg D.total _))) ?_
  apply prod_le_prod (fun _ _ => pow_nonneg (mass_pos' D.nonneg _) _)
  exact fun h hh => pow_le_pow_left₀ (mass_pos' D.nonneg _) (hb _ (by omega) (mem_range.mp hh)) _

theorem move_value {i : ℕ} (hi : i + 1 ≤ D.L) {l : I → ℕ}
    (hl : valid (i + 1) l) (x : I → Ω) :
    D.value (i + 1) l x ≤ D.value i (fun a => min (l a) i) x := by
  apply D.value_le (by omega) (D.value_nonneg _ _ _)
  intro q hq
  refine le_trans ?_ (D.move_weight hi hl q hq)
  apply prod_le_prod (fun _ _ => pow_nonneg (mass_pos' D.nonneg _) _)
  exact fun _ _ => pow_le_pow_of_le_one (mass_pos' D.nonneg _)
    (mass_le_one' D.nonneg D.total _) (Nat.mul_le_mul_right _ (Nat.le_succ i))

theorem weight_eq (i : ℕ) (q : D.K i) :
    D.weight i q = mass (iid D.w)
      (fun z : D.Aux i → Ω => ∀ a, D.low i q (a.fst.val + 1) (z a)) := by
  rw [iid_event, Fintype.prod_sigma]
  simp only [prod_const, card_univ, Fintype.card_fin, weight]
  exact (Fin.prod_univ_eq_prod_range _ _).symm

theorem enlarged [Fintype I] [DecidableEq I] {i : ℕ} (hi : 1 ≤ i) (l : I → ℕ) :
    (∑ x, iid D.w x * D.value i l x) ≤
      mass (iid D.w) (fun z : I ⊕ D.Aux i → Ω => ∃ q, ∀ a, D.test l q a (z a)) := by
  rw [sum_event]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (iid_nonneg D.nonneg x)
  apply D.value_le hi (mass_pos' (iid_nonneg D.nonneg) _)
  intro q hq
  rw [D.weight_eq]
  apply mass_mono' (iid_nonneg D.nonneg)
  intro z hz
  refine ⟨q, ?_⟩
  rintro (a | a)
  · exact hq a
  · exact hz a

end Process
end SmoothedSDP.Multi
