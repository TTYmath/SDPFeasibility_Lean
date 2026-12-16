import SmoothedSDP.XPivotBasic

/-!
# Truncating a Cholesky factor in the first vector test

The Schur complement of a pivot prefix is the Gram matrix of the remaining
columns. Keeping only a band of these columns leaves another Schur complement
as the error. A greedy pivot cutoff bounds every entry of that error.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset Real

variable {n r j : ℕ} {σ τ : Equiv.Perm (Fin n)}

/-- Agreement on the recorded tail fixes the unordered prefix of any
length at least r. -/
theorem prefix_range (he : ∀ l : Fin n, r ≤ l.val → σ l = τ l)
    (hrj : r ≤ j) (hjn : j ≤ n) :
    Set.range (orderedPrefix σ j hjn) = Set.range (orderedPrefix τ j hjn) := by
  have hsub (s t : Equiv.Perm (Fin n)) (h : ∀ l : Fin n, r ≤ l.val → s l = t l) :
      Set.range (orderedPrefix s j hjn) ⊆ Set.range (orderedPrefix t j hjn) := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨a, ha⟩ := t.surjective (orderedPrefix s j hjn l)
    rw [← ha, orderedPrefix_spec t j hjn a]
    by_contra! hja
    have hsame : s a = s (Fin.castLE hjn l) := (h a (hrj.trans hja)).trans ha
    have hlt : a.val < j := s.injective hsame |>.symm ▸ l.isLt
    exact hja.not_gt hlt
  exact Set.Subset.antisymm (hsub σ τ he) (hsub τ σ (fun l hl => (he l hl).symm))

theorem isPivotPrefix_of_agree (he : ∀ l : Fin n, r ≤ l.val → σ l = τ l)
    (hrj : r ≤ j) (hjn : j ≤ n) : IsPivotPrefix τ (orderedPrefix σ j hjn) := by
  intro l
  rw [prefix_range he hrj hjn]
  exact orderedPrefix_spec τ j hjn l

namespace XPivot

variable {H : Matrix (Fin n) (Fin n) ℝ} (P : XPivot H τ)
  {u : Fin r ↪ Fin n} {R ρ : ℝ}

/-- Columns of the Cholesky factor in the original row coordinates. -/
def C : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a l => P.L a l * sqrt (pivotValue H τ l)

theorem C_upper (i j : Fin n) (hij : i < j) : P.C (τ i) j = 0 := by
  rw [C, of_apply, P.upper i j hij, zero_mul]

theorem C_bound (a l : Fin n) : |P.C a l| ≤ sqrt (pivotValue H τ l) := by
  rw [C, of_apply, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_left (sqrt_nonneg _) (P.lbound a l)

theorem C_size (hR : 1 ≤ R) (hH : ∀ i j, |H i j| ≤ R) (a l : Fin n) : |P.C a l| ≤ R := by
  have hp : pivotValue H τ l ≤ H (τ l) (τ l) := by
    have h := prefix_residual_antitone P.pd τ (Nat.zero_le l.val) l.isLt.le (τ l)
    rw [pivotResidual_empty] at h
    exact h
  exact (P.C_bound _ _).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hR,
    hp.trans ((le_abs_self _).trans ((hH _ _).trans (le_self_pow₀ hR (by decide))))⟩)

/-- The order chosen inside the preceding block has no effect on the
trailing Cholesky identity. -/
theorem schur_tail (hu : IsPivotPrefix τ u) (a b : Fin n) :
    pivotResidual H u a b = ∑ l ∈ univ.filter (fun l : Fin n => r ≤ l.val),
      P.C a l * P.C b l := by
  rw [P.residual_coordinates, ← sum_subset (filter_subset (fun l : Fin n => r ≤ l.val) univ)
    (fun l _ hl => by
      rw [P.coordinates_zero hu b l (lt_of_not_ge fun h => hl (mem_filter.mpr ⟨mem_univ _, h⟩)),
        mul_zero])]
  refine sum_congr rfl fun l hl => ?_
  rw [P.coordinates_tail hu _ _ (mem_filter.mp hl).2, C, of_apply, of_apply,
    mul_mul_mul_comm, Real.mul_self_sqrt (P.pivot_pos l).le]
  ring

/-- All entries in the omitted product are small. This includes the
degenerate case in which no columns are omitted. -/
theorem discarded_bound (r' : ℕ) (hp : ∀ l : Fin n, r' ≤ l.val → pivotValue H τ l ≤ ρ)
    (hρ : 0 ≤ ρ) (a b : Fin n) :
    |∑ l ∈ univ.filter (fun l : Fin n => r' ≤ l.val), P.C a l * P.C b l| ≤ ρ := by
  by_cases h : r' < n
  · let j : Fin n := ⟨r', h⟩
    rw [← P.schur_tail (orderedPrefix_spec τ r' h.le)]
    exact pivotResidual_bound P.pd (orderedPrefix τ r' h.le).injective
      ((P.greedy j a).trans (hp j le_rfl)) ((P.greedy j b).trans (hp j le_rfl))
  · have he : (univ.filter (fun l : Fin n => r' ≤ l.val)) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [he, sum_empty, abs_zero]
    exact hρ

/-- Delete the small columns from a true trailing factor. -/
theorem schur_tail_approx {r' : ℕ} (hu : IsPivotPrefix τ u) (hr : r ≤ r')
    (hp : ∀ l : Fin n, r' ≤ l.val → pivotValue H τ l ≤ ρ) (hρ : 0 ≤ ρ) (a b : Fin n) :
    |pivotResidual H u a b - ∑ l ∈ univ.filter (fun l : Fin n => r ≤ l.val ∧ l.val < r'),
      P.C a l * P.C b l| ≤ ρ := by
  have hset : (univ.filter fun l : Fin n => r ≤ l.val ∧ ¬l.val < r') =
      univ.filter (fun l : Fin n => r' ≤ l.val) := by
    ext l
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [P.schur_tail hu, ← sum_filter_add_sum_filter_not _ (fun l : Fin n => l.val < r'),
    filter_filter, filter_filter, hset, add_sub_cancel_left]
  exact P.discarded_bound _ hp hρ a b

end XPivot
end SmoothedSDP.Lattice
