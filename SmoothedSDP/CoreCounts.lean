import SmoothedSDP.BandProduct
import SmoothedSDP.KernelSplit

/-!
# Counting symmetric entries in an initial segment of pivot rows

An unordered pair is outside the core exactly when both of its entries
lie in the unpivoted tail. Among the positions in the core, charge the
first m in increasing order of stage at full cost, breaking ties arbitrarily.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Finset

variable {n r m i : ℕ}

/-- Number of unordered pairs meeting a set of r indices among n. -/
def coreSize (n r : ℕ) := n * r - r * (r - 1) / 2

theorem le_coreSize (hr : 1 ≤ r) (hn : r ≤ n) : n ≤ coreSize n r := by
  unfold coreSize
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_one]
  have h := Nat.mul_le_mul_right k hn
  omega

private theorem triangleDim_twice (n : ℕ) : triangleDim n * 2 = (n + 1) * n := by
  rw [triangleDim, Sym2.card, Fintype.card_fin]
  simpa using (Nat.add_one_mul_choose_eq n 1).symm

theorem coreSize_add_tail (hr : r ≤ n) :
    coreSize n r + triangleDim (n - r) = triangleDim n := by
  have h : r * (r - 1) / 2 * 2 + r = r * r := by
    cases r with
    | zero => simp
    | succ k =>
      rw [← Nat.choose_two_right, ← Nat.add_one_mul_choose_eq, Nat.choose_one_right]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, coreSize]
  have heq : (r + k) * r + triangleDim k = triangleDim (r + k) + r * (r - 1) / 2 :=
    by nlinarith only [triangleDim_twice k, triangleDim_twice (r + k), h]
  have hle := Nat.mul_le_mul_right r (Nat.le_add_right r k)
  omega

/-- Reindex the unrecorded positions by unordered pairs in the remaining tail. -/
theorem core_card (σ : Equiv.Perm (Fin n)) (stage : Fin (triangleDim n) → ℕ)
    (hr : r ≤ n) (h : ∀ a b : Fin n, stage (Fintype.equivFin _ s(a,b)) < i ↔
      (σ.symm a).val < r ∨ (σ.symm b).val < r) :
    (univ.filter fun j => stage j < i).card = coreSize n r := by
  let f : Fin (n - r) → Fin n := fun x => σ ⟨r + x.val, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val (σ.injective hab)
    apply Fin.ext
    exact Nat.add_left_cancel hval
  have hsur (a : Fin n) (ha : r ≤ (σ.symm a).val) : ∃ x, f x = a := by
    refine ⟨⟨(σ.symm a).val - r, by omega⟩, ?_⟩
    apply σ.symm.injective
    simp only [f, Equiv.symm_apply_apply]
    exact Fin.ext (Nat.add_sub_of_le ha)
  let g : Sym2 (Fin (n - r)) → Fin (triangleDim n) :=
    fun c => Fintype.equivFin _ (Sym2.map f c)
  have hg : Function.Injective g :=
    (Fintype.equivFin (Sym2 (Fin n))).injective.comp (Sym2.map.injective hf)
  have heq : (univ.filter fun j => ¬ stage j < i) = univ.image g := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · obtain ⟨c, rfl⟩ := (Fintype.equivFin (Sym2 (Fin n))).surjective y
      induction c using Sym2.ind with
      | _ a b =>
        rw [h, not_or, not_lt, not_lt]
        rintro ⟨ha, hb⟩
        obtain ⟨x, rfl⟩ := hsur a ha
        obtain ⟨y, rfl⟩ := hsur b hb
        exact ⟨s(x,y), rfl⟩
    · rintro ⟨c, rfl⟩
      induction c using Sym2.ind with
      | _ a b =>
        simp only [g, Sym2.map_mk, h, f, Equiv.symm_apply_apply, not_or, not_lt]
        omega
  have hc := card_filter_add_card_filter_not (s := univ)
    (fun j => stage j < i)
  rw [heq, card_image_of_injective _ hg, card_univ, card_univ, Fintype.card_fin] at hc
  exact Nat.add_right_cancel (hc.trans (coreSize_add_tail hr).symm)

/-- Pick the first m elements of a nested sequence of prefixes. At a tie
any extension of the shorter prefix of the right cardinality suffices. -/
private theorem choose_early {α : Type*} [DecidableEq α]
    (P : ℕ → Finset α) (hP : Monotone P) (m L : ℕ) :
    ∃ E ⊆ P L, E.card = min m (P L).card ∧
      ∀ i ≤ L, (P i \ E).card = (P i).card - m := by
  induction L with
  | zero =>
    obtain ⟨E, he, hc⟩ := exists_subset_card_eq (min_le_right m (P 0).card)
    refine ⟨E, he, hc, fun i hi => ?_⟩
    rw [show i = 0 by omega, card_sdiff_of_subset he, hc]
    omega
  | succ L ih =>
    have hs := hP (Nat.le_succ L)
    have hs' := card_le_card hs
    by_cases h : m ≤ (P L).card
    · obtain ⟨E, he, hc, hd⟩ := ih
      rw [min_eq_left h] at hc
      refine ⟨E, he.trans hs, hc.trans (min_eq_left (h.trans hs')).symm, fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl | hi
      · rw [card_sdiff_of_subset (he.trans hs), hc]
      · exact hd _ (Nat.le_of_lt_succ hi)
    · obtain ⟨E, hlo, hhi, hc⟩ := exists_subsuperset_card_eq hs
        (le_min (le_of_not_ge h) hs') (min_le_right _ _)
      refine ⟨E, hhi, hc, fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl | hi
      · rw [card_sdiff_of_subset hhi, hc, Nat.succ_eq_add_one]
        omega
      · have his := hP (Nat.le_of_lt_succ hi)
        rw [sdiff_eq_empty_iff_subset.mpr (his.trans hlo), card_empty,
          Nat.sub_eq_zero_of_le ((card_le_card his).trans (le_of_not_ge h))]

/-- Choose the early positions in increasing order of stage. Differences
of the remaining cumulative counts give the number of late labels per band. -/
theorem core_counts (σ : Equiv.Perm (Fin n)) (k : ℕ → ℕ) (stage : Fin (triangleDim n) → ℕ)
    (hk : ∀ i ≤ levels m, k i ≤ n)
    (h : ∀ i ≤ levels m, ∀ a b : Fin n, stage (Fintype.equivFin _ s(a,b)) < i ↔
      (σ.symm a).val < k i ∨ (σ.symm b).val < k i) :
    ∃ early : Finset (Fin (triangleDim n)), (∀ j ∈ early, stage j < levels m) ∧
      early.card = min m (coreSize n (k (levels m))) ∧
      ∀ i < levels m, lateCount stage early i =
        (coreSize n (k (i + 1)) - m) - (coreSize n (k i) - m) := by
  let P := fun i => univ.filter fun j => stage j < i
  have hP : Monotone P := fun _ _ hij _ hx =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 hij⟩
  have hcard (i) (hi : i ≤ levels m) : (P i).card = coreSize n (k i) :=
    core_card σ stage (hk i hi) (h i hi)
  obtain ⟨E, he, hc, hd⟩ := choose_early P hP m (levels m)
  refine ⟨E, fun j hj => (mem_filter.mp (he hj)).2, ?_, fun i hi => ?_⟩
  · rw [hc, hcard _ le_rfl]
  · have hs : P i \ E ⊆ P (i + 1) \ E := sdiff_subset_sdiff (hP (Nat.le_succ i)) (Subset.refl _)
    have heq : (univ.filter fun j => stage j = i ∧ j ∉ E) =
        (P (i + 1) \ E) \ (P i \ E) := by
      ext j
      by_cases hj : j ∈ E <;> simp [P, hj]
      omega
    rw [lateCount, heq, card_sdiff_of_subset hs, hd _ hi, hd _ hi.le,
      hcard _ hi, hcard _ hi.le]

end SmoothedSDP.Lattice
