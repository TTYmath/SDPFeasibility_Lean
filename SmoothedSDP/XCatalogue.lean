import SmoothedSDP.XRecord
import SmoothedSDP.XWidth

/-!
# Recording the trailing pivots

At each threshold the omitted prefix stops before the first small
pivot, subject to the fixed width of the recorded suffix. The code
contains only that suffix and one integer per scale.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset Scales

variable {n m N s r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)}

private theorem choose_cutoffs (P : XPivot H τ) (N : ℕ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hs : n ^ 100 ≤ s) :
    ∃ a : ℕ → ℕ, Monotone a ∧ (∀ i, a i ≤ n) ∧
      ∀ i < levels m, ∀ j : Fin n, j.val < a i ↔
        (precisionBase N ^ stageNat s (depth m) (i + 1))⁻¹ < pivotValue H τ j := by
  classical
  let b (i : ℕ) := min (i + 1) (levels m)
  let ρ (i : ℕ) := (precisionBase N ^ stageNat s (depth m) (b i))⁻¹
  have hρ : Antitone ρ := by
    intro i j hij
    have hb : b i ≤ b j := min_le_min (Nat.succ_le_succ hij) le_rfl
    have hd : stageNat s (depth m) (b i) ≤ stageNat s (depth m) (b j) := by
      suffices hh : ∀ l, b i ≤ l → l ≤ levels m →
          stageNat s (depth m) (b i) ≤ stageNat s (depth m) l from
        hh _ hb (min_le_right _ _)
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ l _ ih =>
        intro hl
        have hg := stageNat_gap hn hm hmn hs (show l < levels m from hl)
        exact (ih (Nat.le_of_succ_le hl)).trans ((Nat.le_add_right _ _).trans hg.le)
    exact inv_anti₀ (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)
      (pow_le_pow_right₀ (precisionBase_gt_one N).le hd)
  let good (i t : ℕ) := ∀ j : Fin n, t ≤ j.val → pivotValue H τ j ≤ ρ i
  have hex (i) : ∃ t, good i t := ⟨n, fun j hj => (j.isLt.not_ge hj).elim⟩
  let a (i) := Nat.find (hex i)
  refine ⟨a, fun i j hij => Nat.find_mono (fun _ h l hl => (h l hl).trans (hρ hij)),
    fun i => Nat.find_min' (hex i) (fun j hj => (j.isLt.not_ge hj).elim), ?_⟩
  intro i hi j
  have he : ρ i = (precisionBase N ^ stageNat s (depth m) (i + 1))⁻¹ := by
    simp only [ρ, b, min_eq_left (show i + 1 ≤ levels m from hi)]
  rw [← he]
  constructor
  · intro hj
    by_contra! h
    exact Nat.find_min (hex i) hj
      (fun l hl => (P.greedy.antitone P.pd (show j ≤ l from hl)).trans h)
  · intro hj
    exact lt_of_not_ge fun h => hj.not_ge (Nat.find_spec (hex i) j h)

private abbrev XWord (n m r : ℕ) :=
  (Fin (n - r) → Fin n) × (Fin (levels m) → Fin (n + 1))

private def xWord (r : ℕ) (k : XShape n m) : XWord n m r :=
  (fun j => k.σ ⟨r + j.val, by omega⟩,
   fun i => ⟨k.a i.val, Nat.lt_succ_of_le (k.hi _)⟩)

private theorem xWord_count (hn : 3 ≤ n) (hm : 2 ≤ m) (hr : n - r ≤ m) :
    Fintype.card (XWord n m r) ≤ n ^ (20 * m) := by
  have hl : levels m ≤ 4 * m := label_levels_le hm
  have hn' : 1 ≤ n := by omega
  have h : n + 1 ≤ n ^ 2 := by nlinarith
  simp only [XWord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h (levels m))).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hn' (by omega)

private theorem xWord_representatives (hn : 3 ≤ n) (hm : 2 ≤ m) (hr : n - r ≤ m) :
    ∃ I : Finset (XShape n m), I.card ≤ n ^ (20 * m) ∧
      ∀ k : XShape n m, k.r = r → ∃ k' ∈ I, k'.r = r ∧ xWord r k' = xWord r k := by
  classical
  let S := {w : XWord n m r // ∃ k : XShape n m, k.r = r ∧ xWord r k = w}
  let rep : S → XShape n m := fun w => w.property.choose
  refine ⟨univ.image rep, card_image_le.trans ?_, ?_⟩
  · rw [card_univ]
    exact (Fintype.card_le_of_injective (fun w : S => w.val) Subtype.val_injective).trans
      (xWord_count hn hm hr)
  · intro k hk
    let w : S := ⟨xWord r k, k, hk, rfl⟩
    exact ⟨rep w, mem_image_of_mem _ (mem_univ w), w.property.choose_spec⟩

/-- A finite list works simultaneously for all positive definite inputs.
Only the last n−r elements of the pivot order need to match the record. -/
theorem x_catalogue (N : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hmn : m ≤ triangleDim n) (hs : n ^ 100 ≤ s) :
    ∃ I : Finset (XShape n m), I.card ≤ n ^ (20 * m) ∧
      ∀ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef →
        ∃ k ∈ I, ∃ τ, Nonempty (XPivot H τ) ∧ k.Fits N s H τ := by
  have hm₂ := hmn.trans (Contact.widths_le (Nat.zero_le _) true)
  obtain ⟨r, hr, hrm, hlo, hhi⟩ := exists_tail_width (by omega) hmn
  obtain ⟨I, hc, hI⟩ := xWord_representatives hn hm hrm
  refine ⟨I, hc, fun H hp => ?_⟩
  obtain ⟨τ, ⟨P⟩⟩ := exists_xpivot hp
  obtain ⟨a, ha, han, hcut⟩ := choose_cutoffs P N hn hm hm₂ hs
  let k : XShape n m :=
    { r := r
      σ := τ
      a := fun i => max r (a i)
      mono := fun _ _ hij => max_le_max le_rfl (ha hij)
      lo := fun _ => le_max_left _ _
      hi := fun _ => max_le hr (han _)
      large := hlo
      small := hhi }
  obtain ⟨k', hk', hkr, hw⟩ := hI k rfl
  have he (i) (hi : i < levels m) : k'.a i = max r (a i) :=
    congrArg Fin.val (congrFun (congrArg Prod.snd hw) ⟨i, hi⟩)
  refine ⟨k', hk', τ, ⟨P⟩, ?_, ?_, ?_⟩
  · intro j hj
    rw [hkr] at hj
    let l : Fin (n - r) := ⟨j.val - r, by omega⟩
    have hindex : (⟨r + l.val, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_of_le hj)
    have h : k'.σ ⟨r + l.val, by omega⟩ = τ ⟨r + l.val, by omega⟩ :=
      congrFun (congrArg Prod.fst hw) l
    rwa [hindex] at h
  · intro i hi j hj
    rw [he i hi] at hj
    exact le_of_not_gt fun h => (le_of_max_le_right hj).not_gt ((hcut i hi j).mpr h)
  · intro i hi hi' j hj
    rw [hkr, he i hi] at hi'
    rw [he i hi] at hj
    exact ((hcut i hi j).mp (by omega)).le

end SmoothedSDP.Lattice
