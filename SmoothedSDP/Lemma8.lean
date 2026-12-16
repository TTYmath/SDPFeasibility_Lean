import SmoothedSDP.Successive
import SmoothedSDP.OrthogonalFlag
import SmoothedSDP.FlagBasis
import SmoothedSDP.MinVolume
import SmoothedSDP.Lemma8Kernel

/-!
# Lemma 8. Short integer vectors

Part (i) applies to every rational subspace represented by a primitive
row matrix. Part (ii), in Lemma8Kernel, uses optimality at the specified
radius. The factor in the product of lengths is at most n^(7e).
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {p e n : ℕ}

/-- A form of the upper half of Minkowski's second theorem for these
lattices, obtained from a single use of Minkowski's convex body theorem. -/
theorem short_family (Q : Matrix (Fin e) (Fin p) ℤ) (hQ : Function.Surjective Q.mulVec) :
    ∃ v : Fin e → Fin p → ℤ, (∀ i, ∃ z, Qᵀ *ᵥ z = v i) ∧
      LinearIndependent ℝ (fun i => realVec (v i)) ∧ Monotone (fun i => rowLength (v i)) ∧
      (∀ i, 1 ≤ rowLength (v i)) ∧
      ∏ i, rowLength (v i) ≤ ((e : ℝ) + 1) ^ e * height Q := by
  obtain ⟨v, hv, hi, hm, hmin⟩ := successive Q hQ
  obtain ⟨A, hd, hn, hf⟩ := orthogonal_flag_iff Q v hv hi
  have hne : A.det ≠ 0 := abs_pos.mp (hd.symm ▸ zero_lt_one.trans_le (one_le_height hQ))
  have hl (i) : 1 ≤ rowLength (v i) := by
    apply one_le_rowLength
    intro h
    exact hi.ne_zero i (by rw [h, realVec_zero])
  have hmono : Monotone (fun i => rowLength (v i)) := by
    intro i j hij
    simp only [rowLength, ← cast_square]
    exact sqrt_le_sqrt (Nat.cast_le.mpr (hm hij))
  refine ⟨v, hv, hi, hmono, hl, ?_⟩
  rw [← hd]
  refine min_volume_of_index A hne _ (fun i => zero_lt_one.trans_le (hl i))
    (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) e]) ?_
  intro z hz
  let s := univ.filter (fun i => (A *ᵥ realVec z) i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hz
    apply realVec_inj
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr hne))
    rw [realVec_zero, mulVec_zero]
    ext i
    by_contra h'
    exact h ⟨i, mem_filter.mpr ⟨mem_univ i, h'⟩⟩
  let i := s.max' hs
  refine ⟨i, fun k hk => hmono (le_max' s k (mem_filter.mpr ⟨mem_univ k, hk⟩)), ?_⟩
  rw [hn, rowLength_sq, ← cast_square, ← cast_square]
  apply Nat.cast_le.mpr
  apply hmin
  intro hspan
  exact (mem_filter.mp (s.max'_mem hs)).2 ((hf z i).mpr hspan i le_rfl)

/-- Lemma 8(i). The output matrix generates the entire integer lattice.
The row length product is for this basis, including the rank-zero case. -/
theorem lemma8_basis (Q : Matrix (Fin e) (Fin p) ℤ) (hQ : Function.Surjective Q.mulVec)
    (hn : 2 ≤ n) (hp : p ≤ n ^ 2) :
    ∃ B : Matrix (Fin e) (Fin p) ℤ, Function.Surjective B.mulVec ∧
      Set.range Bᵀ.mulVec = Set.range Qᵀ.mulVec ∧ (∀ i, 1 ≤ rowLength (B i)) ∧
      ∏ i, rowLength (B i) ≤ (n : ℝ) ^ (7 * e) * height Q := by
  obtain ⟨v, hv, hi, hm, hpos, hprod⟩ := short_family Q hQ
  obtain ⟨B, hb, heq, hentry⟩ := flag_basis Q hQ v hv hi (fun i => rowLength (v i)) hm
    (fun i => zero_lt_one.trans_le (hpos i)) (fun i => entry_le_rowLength (v i))
  have hrow (i) : 1 ≤ rowLength (B i) := by
    apply one_le_rowLength
    intro h
    exact (row_independent hb).ne_zero i (by rw [h, realVec_zero])
  have hnorm (i) : rowLength (B i) ≤ ((n : ℝ) * (e + 1)) * rowLength (v i) := by
    have h : (∑ j, (B i j : ℝ) ^ 2) ≤ (p : ℝ) * (((e : ℝ) + 1) * rowLength (v i)) ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin p, (((e : ℝ) + 1) * rowLength (v i)) ^ 2 := by
          refine sum_le_sum (fun j _ => ?_)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) _
        _ = _ := by simp
    rw [mul_assoc]
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (zero_le_one.trans (hpos i))), h.trans ?_⟩
    rw [mul_pow (n : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (show (p : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast hp) (sq_nonneg _)
  have he : (e : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
    have h : e + 1 ≤ n^3 := by
      rw [show n^3 = n^2 * n by ring]
      have := (rows_le_cols Q hQ).trans hp
      nlinarith [Nat.mul_le_mul_left (n^2) hn]
    exact_mod_cast h
  refine ⟨B, hb, heq, hrow, ?_⟩
  calc
    _ ≤ ∏ i, ((n : ℝ) * (e + 1)) * rowLength (v i) :=
      prod_le_prod (fun i _ => zero_le_one.trans (hrow i)) (fun i _ => hnorm i)
    _ = ((n : ℝ) * (e + 1)) ^ e * ∏ i, rowLength (v i) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ ((n : ℝ) * (e + 1)) ^ e * (((e : ℝ) + 1) ^ e * height Q) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ ((n : ℝ) * (n : ℝ) ^ 3) ^ e * (((n : ℝ) ^ 3) ^ e * height Q) := by
      have := one_le_height hQ
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, pow_mul,
        show (n : ℝ) * (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = (n : ℝ) ^ 7 by ring]

end SmoothedSDP.Lattice
