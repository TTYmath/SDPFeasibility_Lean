import SmoothedSDP.Solve
import SmoothedSDP.Block
import SmoothedSDP.ZeroEvent
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The constant-bit proposition

Here j designates the first matrix coordinate and last the last constraint.
An injection r reserves n constraint indices different from last. The remaining
centers vanish. Permuting either set of indices does not change the argument.
-/
noncomputable section
namespace SmoothedSDP.Example
open Matrix Finset Sign

variable {n m W : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The n large centers in the construction. -/
def pattern (W : ℕ) (j t : Fin n) : Mat n :=
  of fun a b =>
    if (t = j ∧ a = b ∧ a ≠ j) ∨
       (t ≠ j ∧ ((a = t ∧ b = j) ∨ (a = j ∧ b = t)))
    then 4 * (n : ℝ) * W else 0

def center (W : ℕ) (j : Fin n) (last : Fin m) (r : Fin n → Fin m) : Fin m → Mat n :=
  Function.extend r (pattern W j) fun i =>
    if i = last then single j j (W : ℝ) else 0

def draw (A : Fin m → Mat n) (U : Grid.Sample n m W) (i : Fin m) :=
  A i + Grid.noise (U i)

theorem draw_symm {A : Fin m → Mat n} (ha : ∀ i, (A i).IsHermitian)
    (U : Grid.Sample n m W) (i : Fin m) : (draw A U i).IsHermitian :=
  (ha i).add (isHermitian_iff_isSymm.mpr (Grid.noise_symm _))

theorem center_properties (W : ℕ) (j : Fin n) (last : Fin m)
    (r : Fin n → Fin m) (hr : Function.Injective r) (hrl : ∀ t, r t ≠ last) :
    (∀ i, (center W j last r i).IsHermitian) ∧
    (∀ i a b, ∃ k : ℤ, center W j last r i a b = W * (k : ℝ)) ∧
    (∀ i, center W j last r i j j = if i = last then (W : ℝ) else 0) := by
  have parts (i : Fin m) : (center W j last r i).IsHermitian ∧
      (∀ a b, ∃ k : ℤ, center W j last r i a b = W * (k : ℝ)) ∧
      center W j last r i j j = (if i = last then (W : ℝ) else 0) := by
    by_cases hi : i ∈ Set.range r
    · obtain ⟨t, rfl⟩ := hi
      unfold center
      rw [hr.extend_apply]
      refine ⟨IsHermitian.ext ?_, ?_, ?_⟩
      · intro a b
        simp only [pattern, of_apply, star_trivial]
        split_ifs <;> first | rfl | grind
      · intro a b
        simp only [pattern, of_apply]
        split
        · exact ⟨4 * (n : ℤ), by push_cast; ring⟩
        · exact ⟨0, by simp⟩
      · simp [pattern, hrl, eq_comm (a := j) (b := t)]
    · unfold center
      rw [Function.extend_apply' _ _ _ hi]
      by_cases hil : i = last
      · simp only [if_pos hil]
        refine ⟨IsHermitian.ext (fun a b => by simp [single_apply, and_comm]), ?_, by simp⟩
        intro a b
        rw [single_apply]
        split
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      · simp only [if_neg hil]
        exact ⟨isHermitian_zero, fun a b => ⟨0, by simp⟩, by simp⟩
  exact ⟨fun i => (parts i).1, fun i => (parts i).2.1, fun i => (parts i).2.2⟩

/-- The same diagonal entry gives a feasible rank-one solution for every
realization of the distinguished event. -/
theorem feasible_of_column (j : Fin n) (last : Fin m) (A : Fin m → Mat n)
    (hpos : 0 < A last j j) (hz : ∀ i, i ≠ last → A i j j = 0) :
    Primal A (Pi.single last 1) := by
  refine ⟨single j j (A last j j)⁻¹, ?_, ?_⟩
  · rw [← diagonal_single, posSemidef_diagonal_iff]
    intro i
    rw [Pi.single_apply]
    split <;> positivity
  · ext i
    rw [constraints, trace_mul_single, Pi.single_apply]
    change A i j j * (A last j j)⁻¹ = _
    by_cases hi : i = last
    · simp [hi, hpos.ne']
    · simp [hi, hz i hi]

/-- On the zero event, the first column of this pencil vanishes and its
principal block satisfies the explicit perturbation bound. -/
theorem column_certificate (hw : 0 < W) (j : Fin n) (last : Fin m)
    (r : Fin n → Fin m) (hr : Function.Injective r) (hrl : ∀ t, r t ≠ last)
    (U : Grid.Sample n m W) (A : Fin m → Mat n)
    (hs : ∀ i, (A i).IsHermitian)
    (ha : ∀ t, A (r t) = pattern W j t + Grid.noise (U (r t)))
    (hz : ∀ i, i ≠ last → A i j j = 0) :
    ∃ x : Fin m → ℝ, ‖x‖ = 1 ∧ x last = 0 ∧ (pencil A x).PosSemidef := by
  have hw' : 0 < (W : ℝ) := by exact_mod_cast hw
  have hn (i a b) : |Grid.noise (U i) a b| ≤ (W : ℝ) := by
    simp only [Grid.noise, of_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast (U i s(a,b)).isLt.le
  let N : Mat n := of fun i t => Grid.noise (U (r t)) i j
  obtain ⟨z, hzj, hsum, hsup, hsolve⟩ := solve_column hw' j N (fun i t => hn (r t) i j)
  let x := Function.extend r z (0 : Fin m → ℝ)
  have hx (t) : x (r t) = z t := hr.extend_apply _ _ _
  have hout (i) (hi : i ∉ Set.range r) : x i = 0 := Function.extend_apply' _ _ _ hi
  refine ⟨x, le_antisymm ?_ ?_, hout last (by simpa [Set.mem_range] using hrl), ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    by_cases hi : i ∈ Set.range r
    · obtain ⟨t, rfl⟩ := hi
      rw [hx, Real.norm_eq_abs]
      exact hsup _
    · simp [hout i hi]
  · simpa [hx, hzj] using norm_le_pi_norm x (r j)
  have expand (a b) : pencil A x a b = ∑ t, z t * A (r t) a b := by
    simp only [pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Fintype.sum_of_injective r hr _ _ (fun i hi => by simp [hout i hi])
      (fun t => by rw [hx])).symm
  apply block_psd hw' (pencil_symm hs x) j
  · intro i
    rw [expand]
    by_cases hi : i = j
    · simp [hi, fun t => hz (r t) (hrl t)]
    have hp (t) : pattern W j t i j = if t = i then 4 * (n : ℝ) * W else 0 := by
      simp only [pattern, of_apply]
      split_ifs <;> first | rfl | grind
    simp only [ha, Matrix.add_apply, hp, mul_add, sum_add_distrib, mul_ite, mul_zero,
      Fintype.sum_ite_eq']
    rw [mul_comm (z i)]
    exact hsolve i hi
  · intro i k hi hk
    rw [expand]
    have hp (t) : pattern W j t i k =
        if t = j then (if i = k then 4 * (n : ℝ) * W else 0) else 0 := by
      simp only [pattern, of_apply]
      split_ifs <;> first | rfl | grind
    have hpat : (∑ t, z t * pattern W j t i k) =
        if i = k then 4 * (n : ℝ) * W else 0 := by
      simp_rw [hp, mul_ite, mul_zero]
      rw [Fintype.sum_ite_eq', hzj]
      split <;> simp
    simp only [ha, Matrix.add_apply, mul_add, sum_add_distrib, hpat, add_sub_cancel_left]
    have hnoise := row_bound z (fun t => Grid.noise (U (r t)) i k) (fun t => hn (r t) i k)
    have hle := hnoise.trans (mul_le_mul_of_nonneg_left hsum hw'.le)
    rw [mul_comm (W : ℝ)] at hle
    simpa using hle


/-- Proposition on a constant number of bits. In fact the construction
works for every positive integral W and all m > n ≥ 1. Specialize W to
2^ℓ to obtain the bit replacement model. The event used in the proof
even certifies primal feasibility. -/
theorem constant_bits {n m W : ℕ} (hn : 0 < n) (hm : n < m) (hw : 0 < W) :
    letI : NeZero n := ⟨hn.ne'⟩
    letI : NeZero m := ⟨(hn.trans hm).ne'⟩
    ∃ (A : Fin m → Mat n) (last : Fin m) (hs : ∀ i, (A i).IsHermitian),
      (∀ i a b, ∃ k : ℤ, A i a b = W * (k : ℝ)) ∧
      1 / (W : ℝ) ^ (m - 1) ≤ Grid.prob (fun U : Grid.Sample n m W =>
        fP (draw_symm hs U) (Pi.single last 1) = 0) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨(hn.trans hm).ne'⟩
  let j : Fin n := 0
  let last : Fin m := 0
  have hcard : Fintype.card (Fin n) ≤ Fintype.card {i : Fin m // i ≠ last} := by
    have h := Fintype.card_subtype_compl (fun i : Fin m => i = last)
    simp only [Fintype.card_subtype_eq, Fintype.card_fin] at h
    rw [Fintype.card_fin, h]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let r : Fin n → Fin m := fun t => (e t).val
  have hr : Function.Injective r := fun _ _ h => e.injective (Subtype.ext h)
  have hrl (t) : r t ≠ last := (e t).property
  obtain ⟨hs, hints, hd⟩ := center_properties W j last r hr hrl
  refine ⟨center W j last r, last, hs, hints, ?_⟩
  rw [← Grid.zero_event hw last j]
  apply Grid.prob_mono
  intro U hu
  let A := draw (center W j last r) U
  have hz (i) (hi : i ≠ last) : A i j j = 0 := by
    simp [A, draw, hd, hi, Grid.noise, hu i hi]
  have hpos : 0 < A last j j := by
    simp only [A, draw, Matrix.add_apply, hd, if_true, Grid.noise, of_apply]
    positivity
  have ha (t) : A (r t) = pattern W j t + Grid.noise (U (r t)) := by
    simp only [A, draw, center, hr.extend_apply]
  obtain ⟨x, hx, hlast, hp⟩ := column_certificate hw j last r hr hrl U A (draw_symm hs U) ha hz
  apply le_antisymm
  · exact le_of_not_gt fun h => primal_pos (draw_symm hs U) h (feasible_of_column j last A hpos hz)
  · apply le_trans _ (primal_le (draw_symm hs U) (Pi.single last 1) x hx)
    rw [le_min_iff, nonneg_iff, dotProduct_single, hlast]
    exact ⟨hp, by norm_num⟩

end SmoothedSDP.Example
