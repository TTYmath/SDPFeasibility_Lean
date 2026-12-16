import SmoothedSDP.CutCast
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Finding a strict separating direction

Order the coordinates by rational keys. At the first principal restriction
of H + δ I that fails positive definiteness, the preceding restriction is
positive definite. The padded inverse computes the projection in this
quadratic form onto the earlier coordinates. Completing the square gives a
nonpositive shifted form, hence a strictly negative original form.
-/

namespace SmoothedSDP.Cut
open Matrix Finset

variable {J : Type} [Fintype J] {M : Matrix J J ℝ} {r : J → ℚ} {i : J}

private def Earlier (r : J → ℚ) (i : J) (x : J → ℝ) :=
  ∀ j, x j ≠ 0 → r j < r i

private def Last (r : J → ℚ) (x : J → ℝ) (i : J) :=
  x i ≠ 0 ∧ ∀ j, x j ≠ 0 → r j ≤ r i

omit [Fintype J] in
private theorem last_exists [Finite J] (r : J → ℚ) (x : J → ℝ) (hx : x ≠ 0) :
    ∃ i, Last r x i := by
  classical
  letI := Fintype.ofFinite J
  let s := univ.filter (fun j => x j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_max_image s r hs
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

private theorem first_bad (r : J → ℚ) (hh : M.IsHermitian) (h : ¬ M.PosDef) :
    ∃ (i : J) (x : J → ℝ), Last r x i ∧ x ⬝ᵥ (M *ᵥ x) ≤ 0 ∧
      ∀ y : J → ℝ, Earlier r i y → y ≠ 0 → 0 < y ⬝ᵥ (M *ᵥ y) := by
  classical
  have hb : ∃ x : J → ℝ, x ≠ 0 ∧ x ⬝ᵥ (M *ᵥ x) ≤ 0 := by
    by_contra! hpos
    apply h
    apply PosDef.of_dotProduct_mulVec_pos hh
    intro x hx
    rw [star_trivial]
    exact hpos x hx
  let s := univ.filter fun j => ∃ x : J → ℝ, Last r x j ∧ x ⬝ᵥ (M *ᵥ x) ≤ 0
  have hs : s.Nonempty := by
    obtain ⟨x, hx, he⟩ := hb
    obtain ⟨j, hj⟩ := last_exists r x hx
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, x, hj, he⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_min_image s r hs
  obtain ⟨x, hx, he⟩ := (mem_filter.mp hi).2
  refine ⟨i, x, hx, he, fun y hy hne => ?_⟩
  by_contra! hu
  obtain ⟨j, hj⟩ := last_exists r y hne
  exact (hy j hj.1).not_ge (hm j (mem_filter.mpr ⟨mem_univ _, y, hj, hu⟩))

private theorem self_nonneg (x : J → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun j _ => mul_self_nonneg (x j)

private theorem self_pos {x : J → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private theorem dot_left (h : M.IsHermitian) (x y : J → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  have he : x ᵥ* M = M *ᵥ x := by
    simpa only [h.eq, star_trivial] using vecMul_conjTranspose M x
  rw [dotProduct_mulVec, he]

variable [DecidableEq J] {H : Matrix J J ℝ} {δ : ℝ}

private theorem prior_apply (r : J → ℚ) (i : J) (x : J → ℝ) (j : J) :
    (prior ℝ r i *ᵥ x) j = if r j < r i then x j else 0 := by
  rw [prior, mulVec_diagonal]
  split <;> simp

private theorem block_action (H : Matrix J J ℝ) (δ : ℝ) (r : J → ℚ) (i : J) (x : J → ℝ) :
    block H δ r i *ᵥ x =
      prior ℝ r i *ᵥ (shifted H δ *ᵥ (prior ℝ r i *ᵥ x)) + (x - prior ℝ r i *ᵥ x) := by
  rw [block, add_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private theorem block_pos (hs : (shifted H δ).IsHermitian)
    (hp : ∀ y : J → ℝ, Earlier r i y → y ≠ 0 → 0 < y ⬝ᵥ (shifted H δ *ᵥ y)) :
    (block H δ r i).PosDef := by
  have hP : (prior ℝ r i).IsHermitian := isHermitian_diagonal _
  have hK := (isHermitian_conjTranspose_mul_mul (prior ℝ r i) hs).add
    (isHermitian_one.sub hP)
  rw [hP.eq] at hK
  apply PosDef.of_dotProduct_mulVec_pos (M := block H δ r i) hK
  intro x hx
  have he : Earlier r i (prior ℝ r i *ᵥ x) := by
    intro j hj
    rw [prior_apply] at hj
    exact of_not_not fun h => hj (if_neg h)
  have hc : x ⬝ᵥ (x - prior ℝ r i *ᵥ x) =
      (x - prior ℝ r i *ᵥ x) ⬝ᵥ (x - prior ℝ r i *ᵥ x) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.sub_apply, prior_apply]
    split <;> simp
  rw [star_trivial, block_action, dotProduct_add, dot_left hP, hc]
  by_cases hy : prior ℝ r i *ᵥ x = 0
  · simpa only [hy, sub_zero, zero_dotProduct, zero_add] using self_pos hx
  · exact add_pos_of_pos_of_nonneg (hp _ he hy) (self_nonneg _)

private theorem candidate_data (hK : (block H δ r i).PosDef) :
    let v := candidate H δ r i
    v i = 1 ∧ (∀ j, r i < r j → v j = 0) ∧
      ∀ j, r j < r i → (shifted H δ *ᵥ v) j = 0 := by
  let e : J → ℝ := Pi.single i 1
  let b := prior ℝ r i *ᵥ (shifted H δ *ᵥ e)
  let z := (block H δ r i)⁻¹ *ᵥ b
  have hsolve : block H δ r i *ᵥ z = prior ℝ r i *ᵥ (shifted H δ *ᵥ e) := by
    unfold z
    rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK.isUnit), one_mulVec]
  rw [block_action] at hsolve
  have hz (j : J) (hj : ¬ r j < r i) : z j = 0 := by
    simpa only [Pi.add_apply, Pi.sub_apply, prior_apply, if_neg hj, zero_add, sub_zero]
      using congrFun hsolve j
  have hp : prior ℝ r i *ᵥ z = z := by
    funext j
    rw [prior_apply]
    split
    · rfl
    · next hj => exact (hz j hj).symm
  rw [hp, sub_self, add_zero] at hsolve
  change (e - z) i = 1 ∧ (∀ j, r i < r j → (e - z) j = 0) ∧
    ∀ j, r j < r i → (shifted H δ *ᵥ (e - z)) j = 0
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, hz i (lt_irrefl _), sub_zero, e, Pi.single_eq_same]
  · intro j hj
    have hji : j ≠ i := fun he => hj.ne (congrArg r he.symm)
    simp only [Pi.sub_apply, hz j hj.not_gt, e, Pi.single_eq_of_ne hji, sub_zero]
  · intro j hj
    rw [mulVec_sub, Pi.sub_apply, sub_eq_zero]
    simpa only [prior_apply, if_pos hj] using congrFun hsolve.symm j

omit [DecidableEq J] in
private theorem complete_square {x v : J → ℝ} (hr : Function.Injective r)
    (hh : M.IsHermitian) (hx : Last r x i) (hq : x ⬝ᵥ (M *ᵥ x) ≤ 0)
    (hp : ∀ y : J → ℝ, Earlier r i y → y ≠ 0 → 0 < y ⬝ᵥ (M *ᵥ y))
    (hi : v i = 1) (hs : ∀ j, r i < r j → v j = 0)
    (ho : ∀ j, r j < r i → (M *ᵥ v) j = 0) :
    v ⬝ᵥ (M *ᵥ v) ≤ 0 := by
  let y := x - x i • v
  have hy : Earlier r i y := by
    intro j hj
    rcases lt_trichotomy (r j) (r i) with h | h | h
    · exact h
    · obtain rfl := hr h
      exact False.elim (hj (by simp [y, hi]))
    · have hz : x j = 0 := by
        by_contra hne
        exact h.not_ge (hx.2 j hne)
      exact False.elim (hj (by simp [y, hz, hs j h]))
  have hyq : 0 ≤ y ⬝ᵥ (M *ᵥ y) := by
    by_cases h : y = 0
    · rw [h, zero_dotProduct]
    · exact (hp _ hy h).le
  have hc : y ⬝ᵥ (M *ᵥ v) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases h : y j = 0
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_right _ (ho j (hy j h))
  have hc' : v ⬝ᵥ (M *ᵥ y) = 0 := by
    rw [dot_left hh, dotProduct_comm, hc]
  have he : x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ (M *ᵥ y) + (x i)^2 * (v ⬝ᵥ (M *ᵥ v)) := by
    conv_lhs => rw [show x = y + x i • v from (sub_add_cancel _ _).symm]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hc, hc', mul_zero, zero_add, add_zero]
    ring
  by_contra! hv
  exact hq.not_gt (he.symm ▸ add_pos_of_nonneg_of_pos hyq (mul_pos (sq_pos_of_ne_zero hx.1) hv))

theorem exists_negative (hr : Function.Injective r) (hh : H.IsHermitian)
    (hd : 0 < δ) (h : ¬ (H + δ • 1).PosDef) :
    ∃ i, candidate H δ r i ⬝ᵥ (H *ᵥ candidate H δ r i) < 0 := by
  have hs : (shifted H δ).IsHermitian :=
    hh.add (isHermitian_one.smul (star_trivial δ))
  obtain ⟨i, x, hx, hq, hp⟩ := first_bad r hs h
  obtain ⟨hi, hv, ho⟩ := candidate_data (block_pos hs hp)
  have he := complete_square hr hs hx hq hp hi hv ho
  have hn : candidate H δ r i ≠ 0 := fun hz => by
    rw [hz, Pi.zero_apply] at hi
    exact zero_ne_one hi
  rw [shifted, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at he
  exact ⟨i, lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hd (self_pos hn))) he⟩

theorem exists_negative_rat {A : Matrix J J ℚ} {d : ℚ} (hr : Function.Injective r)
    (hh : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian) (hd : 0 < d)
    (h : ¬ (A.map (Rat.cast : ℚ → ℝ) + (d : ℝ) • 1).PosDef) :
    ∃ i, candidate A d r i ⬝ᵥ (A *ᵥ candidate A d r i) < 0 := by
  obtain ⟨i, hi⟩ := exists_negative hr hh (by exact_mod_cast hd : 0 < (d : ℝ)) h
  have he := quadratic_cast A (candidate A d r i)
  rw [candidate_cast] at he
  rw [← he] at hi
  exact ⟨i, by exact_mod_cast hi⟩

end SmoothedSDP.Cut
