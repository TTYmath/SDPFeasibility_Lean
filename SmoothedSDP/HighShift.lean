import SmoothedSDP.Translation

/-!
# Choosing shifts before encoding digits

Use a finite grid of shifts. All normalized coordinates may be functions
of the preceding shifts and the input. Even a single common shift in every
coordinate at each step leaves enough inputs, by a counting argument.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Finset


variable {Ω : Type*} {t d : ℕ} {ν : ℝ}

open Classical in
private theorem prune_one (S : Finset Ω) (ht : 0 < t) (good : Ω → Fin t → Prop)
    (hbad : ∀ x, (univ.filter fun a => ¬ good x a).card ≤ d) :
    ∃ a : Fin t, (S.filter fun x => ¬ good x a).card * t ≤ S.card * d := by
  classical
  let f (a : Fin t) := (S.filter fun x => ¬ good x a).card
  have hsum : ∑ a, f a ≤ S.card * d := by
    calc
      _ = ∑ x ∈ S, (univ.filter fun a => ¬ good x a).card := by
        simp only [f, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ S, d := sum_le_sum fun x _ => hbad x
      _ = _ := by simp
  obtain ⟨a, _, ha⟩ := exists_min_image univ f ⟨⟨0,ht⟩,mem_univ _⟩
  refine ⟨a,le_trans ?_ hsum⟩
  calc
    _ = ∑ _ : Fin t, f a := by simp [mul_comm, f]
    _ ≤ _ := sum_le_sum ha

open Classical in
/-- Adaptive pruning on a finite set. At each step and for each input
at most d of the t choices are forbidden, for every preceding history. -/
theorem adaptive_prune (S : Finset Ω) (N d t : ℕ) (ht : 0 < t)
    (hsize : 2 * N * d ≤ t)
    (good : (i : ℕ) → (Fin i → Fin t) → Ω → Fin t → Prop)
    (hbad : ∀ i < N, ∀ h x, (univ.filter fun a => ¬ good i h x a).card ≤ d) :
    ∃ a : ℕ → Fin t, ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ i < N, ∀ x ∈ T, good i (fun j => a j.val) x (a i) := by
  classical
  have main (k : ℕ) (hk : k ≤ N) : ∃ a : ℕ → Fin t, ∃ T ⊆ S,
      S.card * t ≤ T.card * t + k * S.card * d ∧
      ∀ i < k, ∀ x ∈ T, good i (fun j => a j.val) x (a i) := by
    induction k with
    | zero => exact ⟨fun _ => ⟨0,ht⟩,S,Subset.rfl,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨a,T,hT,hloss,hprev⟩ := ih (by omega)
      let g := good k (fun j => a j.val)
      obtain ⟨b,hb⟩ := prune_one T ht g (hbad k hk _)
      let U := T.filter fun x => g x b
      have hU : U ⊆ T := filter_subset _ _
      have hcard : U.card + (T.filter fun x => ¬ g x b).card = T.card :=
        card_filter_add_card_filter_not _
      refine ⟨Function.update a k b, U, hU.trans hT, ?_, ?_⟩
      · have hh := hb.trans (Nat.mul_le_mul_right d (card_le_card hT))
        have he := congrArg (fun l => l * t) hcard
        rw [Nat.add_mul] at he
        rw [Nat.succ_mul, Nat.add_mul]
        omega
      · intro i hi x hx
        have he : (fun j : Fin i => Function.update a k b j.val) = (fun j => a j.val) := by
          funext j
          exact Function.update_of_ne (by omega) _ _
        rw [he]
        rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hi'
        · rw [Function.update_self]
          exact (mem_filter.mp hx).2
        · rw [Function.update_of_ne hi'.ne]
          exact hprev i hi' x (hU hx)
  obtain ⟨a,T,hT,hloss,hpass⟩ := main N le_rfl
  refine ⟨a,T,hT,?_,hpass⟩
  apply Nat.le_of_mul_le_mul_right _ ht
  have hh : 2 * (N * S.card * d) ≤ S.card * t := by
    rw [show 2 * (N * S.card * d) = S.card * (2 * N * d) by ring]
    exact Nat.mul_le_mul_left _ hsize
  rw [Nat.mul_assoc]
  omega


/-- Boundary avoidance after dividing the coordinate by the side length. -/
def ShiftSafe (ν x : ℝ) (a : Fin t) : Prop :=
  ∀ k : ℤ, ν < |x - ((k : ℝ) + (a.val : ℝ) / t)|

open Classical in
/-- Distinct shifts have distinct boundary positions separated by at least
1/t, hence each scalar excludes at most one shift. -/
theorem bad_shift_card (ht : 0 < t) (hν : 2 * ν * t < 1) (x : ℝ) :
    (univ.filter fun a : Fin t => ¬ ShiftSafe ν x a).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  replace ha := (mem_filter.mp ha).2
  replace hb := (mem_filter.mp hb).2
  unfold ShiftSafe at ha hb
  push Not at ha hb
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have h : |((a.val : ℝ) + j * t) - ((b.val : ℝ) + k * t)| < 1 := by
    rw [show ((a.val : ℝ) + j * t) - ((b.val : ℝ) + k * t) =
         ((x - ((k : ℝ) + (b.val : ℝ) / t)) -
           (x - ((j : ℝ) + (a.val : ℝ) / t))) * t by field_simp; ring,
        abs_mul, abs_of_pos ht']
    apply lt_of_le_of_lt _ hν
    rw [two_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hk hj)) ht'.le
  have h' : |((a.val : ℤ) + j * t) - ((b.val : ℤ) + k * t)| < 1 := by exact_mod_cast h
  have he : (a.val : ℤ) + j * t = (b.val : ℤ) + k * t := by
    rw [abs_lt] at h'
    omega
  have hm := congrArg (fun z : ℤ => z % t) he
  change ((a.val : ℤ) + j * t) % t = ((b.val : ℤ) + k * t) % t at hm
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast a.isLt),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.isLt)] at hm
  exact Fin.ext (by exact_mod_cast hm)

open Classical in
theorem bad_grid_card (ht : 0 < t) (hν : 2 * ν * t < 1) (z : Fin d → ℝ) :
    (univ.filter fun a : Fin t => ¬ ∀ j, ShiftSafe ν (z j) a).card ≤ d := by
  classical
  let F (j : Fin d) := univ.filter fun a : Fin t => ¬ ShiftSafe ν (z j) a
  have hsub : (univ.filter fun a : Fin t => ¬ ∀ j, ShiftSafe ν (z j) a) ⊆ univ.biUnion F := by
    intro a ha
    obtain ⟨j,hj⟩ := not_forall.mp (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun j _ => bad_shift_card ht hν (z j))).trans (by simp)

/-- Simultaneous shifted-cell retention, with arbitrary history-dependent
normalized coordinates. Ignore steps or coordinates that are not used. -/
theorem grid_retention (S : Finset Ω) (N d t : ℕ) (ht : 0 < t)
    (hsize : 2 * N * d ≤ t) (hν : 2 * ν * t < 1)
    (z : (i : ℕ) → (Fin i → Fin t) → Ω → Fin d → ℝ) :
    ∃ a : ℕ → Fin t, ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ i < N, ∀ x ∈ T, ∀ j, ShiftSafe ν (z i (fun l => a l.val) x j) (a i) :=
  adaptive_prune S N d t ht hsize (fun i h x a => ∀ j, ShiftSafe ν (z i h x j) a)
    (by
      intro i _ h x
      refine le_trans (card_le_card ?_) (bad_grid_card ht hν (z i h x))
      simp only [subset_iff, mem_filter]
      exact fun _ ha => ha)

/-- Appendix C uses ν = 1/H. The finite grid has enough points whenever
H exceeds four times the total number of scalar coordinates plus two. -/
theorem grid_retention_H (S : Finset Ω) (N d : ℕ) {H : ℝ}
    (hH : 2 * ((2 * N * d + 1 : ℕ) : ℝ) < H)
    (z : (i : ℕ) → (Fin i → Fin (2 * N * d + 1)) → Ω → Fin d → ℝ) :
    ∃ a : ℕ → Fin (2 * N * d + 1), ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ i < N, ∀ x ∈ T, ∀ j, ShiftSafe H⁻¹ (z i (fun l => a l.val) x j) (a i) := by
  have h₀ : 0 < H := lt_of_le_of_lt (by positivity) hH
  refine grid_retention S N d _ (by omega) (by omega) ?_ z
  rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one h₀]
  exact hH

/-- Center of the shifted cell containing x, in the original units. -/
def shiftCenter (a : Fin t) (k x : ℝ) :=
  k * ((⌊x / k - (a.val : ℝ) / t⌋ : ℝ) + (a.val : ℝ) / t + 1 / 2)

theorem ShiftSafe.center {H k x : ℝ} {a : Fin t}
    (h : ShiftSafe H⁻¹ (x / k) a) (hH : 0 < H) (hk : 0 < k) :
    H * |x - shiftCenter a k x| ≤ H * k / 2 - k := by
  let u := (a.val : ℝ) / t
  let j := ⌊x / k - u⌋
  have h₁ : (j : ℝ) ≤ x / k - u := Int.floor_le _
  have h₂ : x / k - u < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hl : H⁻¹ < |x / k - ((j : ℝ) + u)| := h j
  have hu : H⁻¹ < |x / k - (((j + 1 : ℤ) : ℝ) + u)| := h (j + 1)
  rw [abs_of_nonneg (by linarith only [h₁])] at hl
  rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith only [h₂])] at hu
  have h₃ : |x / k - ((j : ℝ) + u + 1 / 2)| ≤ 1 / 2 - H⁻¹ := by
    rw [abs_le]
    constructor <;> linarith only [hl,hu]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk, mul_sub, mul_div_cancel₀ _ hk.ne'] at h₄
  exact (mul_le_mul_of_nonneg_left h₄ hH.le).trans_eq (by
    rw [mul_sub, mul_sub, ← mul_assoc H k H⁻¹, mul_right_comm H k H⁻¹, mul_inv_cancel₀ hH.ne']
    ring)

theorem shiftCenter_gap {k x y : ℝ} {a : Fin t} (hk : 0 < k)
    (h : shiftCenter a k x ≠ shiftCenter a k y) :
    k ≤ |shiftCenter a k x - shiftCenter a k y| := by
  let u := (a.val : ℝ) / t
  have hj : ⌊x / k - u⌋ ≠ ⌊y / k - u⌋ := by
    intro he
    apply h
    unfold shiftCenter
    rw [show ⌊x / k - (a.val : ℝ) / t⌋ = _ from he]
  have hi : (1 : ℤ) ≤ |⌊x / k - u⌋ - ⌊y / k - u⌋| := by
    rw [le_abs]
    omega
  unfold shiftCenter
  rw [← mul_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos hk]
  exact le_mul_of_one_le_right hk.le (by exact_mod_cast hi)

/-- Two points retained in the same history satisfy the grid inequalities
used in the decoding estimate. -/
theorem grid_of_shift {ι : Type*} [Fintype ι] {b b' : EuclideanSpace ℝ ι}
    {H k : ℝ} {a : Fin t} (hH : 0 < H) (hk : 0 < k) (hd : (Fintype.card ι : ℝ) ≤ H)
    (h : ∀ i, ShiftSafe H⁻¹ (b i / k) a) (h' : ∀ i, ShiftSafe H⁻¹ (b' i / k) a) :
    Grid H k b b' (WithLp.toLp 2 (fun i => shiftCenter a k (b i)))
      (WithLp.toLp 2 (fun i => shiftCenter a k (b' i))) :=
  grid_of_cells hH hk hd (fun i => (h i).center hH hk) (fun i => (h' i).center hH hk)
    (fun i => shiftCenter_gap (a := a) (x := b i) (y := b' i) hk)

end SmoothedSDP.Translation
