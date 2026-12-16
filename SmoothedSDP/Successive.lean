import SmoothedSDP.OptimalKernel

/-!
# Successive minima of the integer row lattice

At each step minimize the squared Euclidean length, a natural number,
outside the real span of earlier rows. This directly gives the flag used
for the volume and basis arguments.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Module Submodule Real
variable {p e : ℕ}

theorem row_independent {Q : Matrix (Fin e) (Fin p) ℤ} (hQ : Function.Surjective Q.mulVec) :
    LinearIndependent ℝ (fun i => realVec (Q i)) := by
  obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
  let T := (toReal Bᵀ)
  have h : T * (toReal Q)ᵀ = 1 := by
    change Bᵀ.map (Int.castRingHom ℝ) * Qᵀ.map (Int.castRingHom ℝ) = _
    rw [← Matrix.map_mul, ← transpose_mul, hB, transpose_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  change LinearIndependent ℝ (toReal Q)ᵀ.col
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  have := congrArg T.mulVec he
  rwa [mulVec_mulVec, mulVec_mulVec, h, one_mulVec, one_mulVec] at this

/-- A row from the integer lattice escapes any smaller-dimensional span. -/
theorem next_row {Q : Matrix (Fin e) (Fin p) ℤ} (hQ : Function.Surjective Q.mulVec)
    (i : Fin e) (u : Set.Iio i → Fin p → ℤ) :
    ∃ v ∈ Set.range Qᵀ.mulVec, realVec v ∉ span ℝ (Set.range (realVec ∘ u)) := by
  let V := span ℝ (Set.range (realVec ∘ u))
  have hlt : finrank ℝ V < e := by
    apply lt_of_le_of_lt (finrank_range_le_card (realVec ∘ u))
    rw [Fintype.card_Iio, Fin.card_Iio]
    exact i.isLt
  by_contra! hall
  have hle : span ℝ (Set.range (fun i => realVec (Q i))) ≤ V := by
    apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply hall
    exact ⟨Pi.single k 1, by rw [mulVec_single_one]; rfl⟩
  have hh := finrank_mono hle
  rw [finrank_span_eq_card (row_independent hQ), Fintype.card_fin] at hh
  exact hlt.not_ge hh

def square (x : Fin p → ℤ) := ∑ i, (x i).natAbs ^ 2

theorem cast_square (x : Fin p → ℤ) :
    (square x : ℝ) = ∑ i, (x i : ℝ) ^ 2 := by
  simp [square, sq_abs]

theorem square_pos {x : Fin p → ℤ} (hx : x ≠ 0) : 0 < square x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _,
    pow_pos (Int.natAbs_pos.mpr hi) _⟩

/-- Euclidean length of a row of integer coefficients. -/
def rowLength (x : Fin p → ℤ) : ℝ := Real.sqrt (∑ i, (x i : ℝ) ^ 2)

theorem one_le_rowLength {x : Fin p → ℤ} (hx : x ≠ 0) : 1 ≤ rowLength x := by
  rw [rowLength, ← cast_square]
  exact Real.one_le_sqrt.mpr (by exact_mod_cast square_pos hx)

theorem rowLength_sq (x : Fin p → ℤ) : rowLength x ^ 2 = ∑ i, (x i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem entry_le_rowLength (x : Fin p → ℤ) (i : Fin p) : |(x i : ℝ)| ≤ rowLength x :=
  abs_le_of_sq_le_sq (by
    rw [rowLength_sq]
    exact Finset.single_le_sum (f := fun k => (x k : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (Real.sqrt_nonneg _)

theorem independent_flag {x : Fin e → Fin p → ℝ}
    (h : ∀ i, x i ∉ span ℝ (x '' (Set.Iio i))) : LinearIndependent ℝ x := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  by_contra hj
  let s := univ.filter (fun i => g i ≠ 0)
  have hs : s.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let i := s.max' hs
  have hi : g i ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  let V := span ℝ (x '' Set.Iio i)
  apply h i
  apply (V.smul_mem_iff hi).mp
  rw [← add_sum_erase _ _ (mem_univ i)] at hg
  rw [eq_neg_of_add_eq_zero_left hg]
  apply V.neg_mem
  refine V.sum_mem (fun k hk => ?_)
  by_cases hzero : g k = 0
  · rw [hzero, zero_smul]
    exact V.zero_mem
  have hle : k ≤ i := le_max' s _ (mem_filter.mpr ⟨mem_univ _, hzero⟩)
  exact V.smul_mem _ (subset_span ⟨k, lt_of_le_of_ne hle (mem_erase.mp hk).1, rfl⟩)

/-- Independent integer rows chosen by the shortest length outside
the previously constructed span, including the case of no rows. -/
theorem successive (Q : Matrix (Fin e) (Fin p) ℤ) (hQ : Function.Surjective Q.mulVec) :
    ∃ v : Fin e → Fin p → ℤ, (∀ i, ∃ z, Qᵀ *ᵥ z = v i) ∧
      LinearIndependent ℝ (fun i => realVec (v i)) ∧
      Monotone (fun i => square (v i)) ∧
      ∀ i, ∀ z : Fin e → ℤ,
        realVec (Qᵀ *ᵥ z) ∉ span ℝ ((fun k => realVec (v k)) '' Set.Iio i) →
          square (v i) ≤ square (Qᵀ *ᵥ z) := by
  classical
  let S (i : Fin e) (u : ∀ k, k < i → Fin p → ℤ) :=
    span ℝ (Set.range (fun k : Set.Iio i => realVec (u k.val k.property)))
  have step (i) (u) : ∃ x ∈ Set.range Qᵀ.mulVec, realVec x ∉ S i u ∧
      ∀ y ∈ Set.range Qᵀ.mulVec, realVec y ∉ S i u → square x ≤ square y := by
    let P := fun m => ∃ x ∈ Set.range Qᵀ.mulVec, realVec x ∉ S i u ∧ square x = m
    have h : ∃ m, P m := by
      obtain ⟨x, hx, hne⟩ := next_row hQ i (fun k => u k.val k.property)
      exact ⟨_, x, hx, hne, rfl⟩
    obtain ⟨x, hx, hne, he⟩ := Nat.find_spec h
    exact ⟨x, hx, hne, fun y hy hn => he.trans_le (Nat.find_min' h ⟨y, hy, hn, rfl⟩)⟩
  let F := fun i u => Classical.choose (step i u)
  let v := wellFounded_lt.fix (C := fun _ : Fin e => Fin p → ℤ) F
  let V := fun i => span ℝ ((fun k => realVec (v k)) '' Set.Iio i)
  have spec (i) : v i ∈ Set.range Qᵀ.mulVec ∧ realVec (v i) ∉ V i ∧
      ∀ y ∈ Set.range Qᵀ.mulVec, realVec y ∉ V i → square (v i) ≤ square y := by
    have he : v i = F i (fun k _ => v k) := WellFounded.fix_eq _ _ i
    rw [he]
    unfold V
    rw [Set.image_eq_range]
    exact Classical.choose_spec (step i (fun k _ => v k))
  refine ⟨v, fun i => (spec i).1, independent_flag (fun i => (spec i).2.1), ?_,
    fun i z => (spec i).2.2 _ ⟨z, rfl⟩⟩
  intro i j hij
  exact (spec i).2.2 _ (spec j).1 (fun hh => (spec j).2.1
    (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hij)) hh))

end SmoothedSDP.Lattice
