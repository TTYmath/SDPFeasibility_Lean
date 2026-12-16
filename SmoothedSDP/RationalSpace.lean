import SmoothedSDP.OptimalKernel

/-!
# The intrinsic profile of rational subspaces

Each rational subspace admits a surjective integer row matrix. Its rows
form a basis of all the integer points in that subspace. Changing that
basis leaves the Gram determinant unchanged, so both height and the
approximation cost are properties of the subspace.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Submodule Module
variable {p e j : ℕ}

/-- Real span of the rows of an integer matrix. -/
def realRowSpace (Q : Matrix (Fin e) (Fin p) ℤ) : Submodule ℝ (Fin p → ℝ) :=
  LinearMap.range (toReal Q)ᵀ.toLin'

theorem mem_realRowSpace (Q : Matrix (Fin e) (Fin p) ℤ) (x : Fin p → ℝ) :
    x ∈ realRowSpace Q ↔ ∃ y, (toReal Q)ᵀ.mulVec y = x := Iff.rfl

theorem realRowSpace_rational (Q : Matrix (Fin e) (Fin p) ℤ) : RationalSpan (realRowSpace Q) := by
  refine ⟨Set.range Q.row, ?_⟩
  rw [realRowSpace, range_toLin', Matrix.col_transpose, ← Set.range_comp]
  rfl

theorem finrank_realRowSpace {Q : Matrix (Fin e) (Fin p) ℤ}
    (hQ : Function.Surjective Q.mulVec) : finrank ℝ (realRowSpace Q) = e := by
  obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
  have hinv : toReal Q * toReal B = 1 := by
    change Q.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hleft : Function.LeftInverse (toReal B)ᵀ.mulVec (toReal Q)ᵀ.toLin' := by
    intro x
    rw [toLin'_apply, mulVec_mulVec, ← Matrix.transpose_mul, hinv, transpose_one, one_mulVec]
  rw [realRowSpace, LinearMap.finrank_range_of_inj hleft.injective, finrank_pi, Fintype.card_fin]

/-- Orthogonality to all rows is equivalent to orthogonality to their real span. -/
theorem kernel_iff_row_orthogonal (Q : Matrix (Fin e) (Fin p) ℤ) (x : Fin p → ℝ) :
    toReal Q *ᵥ x = 0 ↔ ∀ w ∈ realRowSpace Q, w ⬝ᵥ x = 0 := by
  constructor
  · rintro hx w ⟨y, rfl⟩
    rw [toLin'_apply, mulVec_transpose, ← dotProduct_mulVec, hx, dotProduct_zero]
  · intro h
    funext i
    exact h ((toReal Q).row i) (by
      rw [realRowSpace, range_toLin', Matrix.col_transpose]
      exact subset_span (Set.mem_range_self i))

theorem integer_mem_realRowSpace {Q : Matrix (Fin e) (Fin p) ℤ}
    (hQ : Function.Surjective Q.mulVec) (z : Fin p → ℤ) :
    realVec z ∈ realRowSpace Q ↔ ∃ a, Qᵀ.mulVec a = z := by
  constructor
  · exact fun hz => (integer_row_basis Q hQ z hz).exists
  · rintro ⟨a, rfl⟩
    exact ⟨realVec a, realVec_mul Qᵀ a⟩

/-- Take a primitive quotient of the orthogonal complement. Its rows give
an integer basis of the lattice of all integer points in the original space. -/
theorem rational_space (V : Submodule ℝ (Fin p → ℝ)) (hv : RationalSpan V) :
    ∃ e : ℕ, ∃ Q : Matrix (Fin e) (Fin p) ℤ, Function.Surjective Q.mulVec ∧
      e = finrank ℝ V ∧
      (∀ x, x ∈ V ↔ ∃ y, (toReal Q)ᵀ.mulVec y = x) ∧
      (∀ z : Fin p → ℤ, realVec z ∈ V ↔ ∃ a, Qᵀ.mulVec a = z) := by
  obtain ⟨j, B, _, hB⟩ := primitive_quotient V hv
  obtain ⟨e, Q, hQ, hk⟩ := primitive_quotient (realRowSpace B) (realRowSpace_rational B)
  have heq : V = realRowSpace Q := by
    apply Submodule.ext
    intro x
    rw [← hB, kernel_iff_row_orthogonal B, mem_realRowSpace, ← orthogonal_ker_iff hQ]
    simp only [hk]
  rw [heq]
  exact ⟨e, Q, hQ, (finrank_realRowSpace hQ).symm, mem_realRowSpace Q,
    integer_mem_realRowSpace hQ⟩

theorem transpose_injective_of_surjective {Q : Matrix (Fin e) (Fin p) ℤ}
    (hQ : Function.Surjective Q.mulVec) : Function.Injective Qᵀ.mulVec := by
  obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
  refine Function.LeftInverse.injective (g := Bᵀ.mulVec) fun a => ?_
  rw [mulVec_mulVec, ← transpose_mul, hB, transpose_one, one_mulVec]

private theorem factor_lattice_le {Q : Matrix (Fin e) (Fin p) ℤ}
    {B : Matrix (Fin j) (Fin p) ℤ} (h : Set.range Qᵀ.mulVec ⊆ Set.range Bᵀ.mulVec) :
    ∃ M : Matrix (Fin e) (Fin j) ℤ, M * B = Q := by
  have hrow (i : Fin e) : ∃ a, Bᵀ *ᵥ a = Q.row i :=
    h ⟨Pi.single i 1, by rw [mulVec_single_one, col_transpose]⟩
  choose m hm using hrow
  refine ⟨Matrix.of m, ?_⟩
  ext i k
  have hi := hm i
  rw [mulVec_transpose] at hi
  exact congrFun hi k

private theorem surjective_basis_change {Q : Matrix (Fin e) (Fin p) ℤ}
    {B : Matrix (Fin j) (Fin p) ℤ} {M : Matrix (Fin e) (Fin j) ℤ}
    {N : Matrix (Fin j) (Fin e) ℤ} (hQ : Function.Injective Qᵀ.mulVec)
    (hM : M * B = Q) (hN : N * Q = B) : Function.Surjective M.mulVec := by
  refine mulVec_surjective_iff_exists_right_inverse.mpr ⟨N, ?_⟩
  apply Matrix.transpose_injective
  apply Matrix.mulVec_injective
  funext x
  apply hQ
  rw [mulVec_mulVec, ← transpose_mul, Matrix.mul_assoc, hN, hM, transpose_one, one_mulVec]

/-- Any two integer bases of the same lattice have the same Gram height.
This applies to nonsaturated lattices as well. -/
theorem height_eq_of_lattice_eq {Q : Matrix (Fin e) (Fin p) ℤ}
    {B : Matrix (Fin j) (Fin p) ℤ} (hQ : Function.Injective Qᵀ.mulVec)
    (hB : Function.Injective Bᵀ.mulVec) (h : Set.range Qᵀ.mulVec = Set.range Bᵀ.mulVec) :
    height Q = height B := by
  obtain ⟨M, hM⟩ := factor_lattice_le h.le
  obtain ⟨N, hN⟩ := factor_lattice_le h.ge
  have hm := surjective_basis_change hQ hM hN
  have hn := surjective_basis_change hB hN hM
  have hj : j = e := le_antisymm (rows_le_cols N hn) (rows_le_cols M hm)
  have hd := (change_rows (finCongr hj) M hm B).1
  rw [hM] at hd
  rw [height, height, hd]

/-- The covolume of the integer points in a rational subspace. The defining
set is a singleton because an integer basis exists and all bases agree. -/
def spaceHeight (V : Submodule ℝ (Fin p → ℝ)) : ℝ :=
  sInf {h : ℝ | ∃ e : ℕ, ∃ Q : Matrix (Fin e) (Fin p) ℤ,
    Function.Injective Qᵀ.mulVec ∧
    (∀ z : Fin p → ℤ, realVec z ∈ V ↔ ∃ a, Qᵀ.mulVec a = z) ∧ h = height Q}

theorem spaceHeight_eq_of_basis {V : Submodule ℝ (Fin p → ℝ)}
    {Q : Matrix (Fin e) (Fin p) ℤ} (hQ : Function.Injective Qᵀ.mulVec)
    (hV : ∀ z : Fin p → ℤ, realVec z ∈ V ↔ ∃ a, Qᵀ.mulVec a = z) :
    spaceHeight V = height Q := by
  unfold spaceHeight
  rw [← csInf_singleton (height Q)]
  congr 1
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨e, Q, hQ, hV, rfl⟩, ?_⟩
  rintro _ ⟨j, B, hB, hBv, rfl⟩
  exact height_eq_of_lattice_eq hB hQ (Set.ext fun z => (hBv z).symm.trans (hV z))

theorem spaceHeight_realRowSpace {Q : Matrix (Fin e) (Fin p) ℤ}
    (hQ : Function.Surjective Q.mulVec) : spaceHeight (realRowSpace Q) = height Q :=
  spaceHeight_eq_of_basis (transpose_injective_of_surjective hQ) (integer_mem_realRowSpace hQ)

theorem height_eq_of_realRowSpace_eq {Q : Matrix (Fin e) (Fin p) ℤ}
    {B : Matrix (Fin j) (Fin p) ℤ} (hQ : Function.Surjective Q.mulVec)
    (hB : Function.Surjective B.mulVec) (h : realRowSpace Q = realRowSpace B) :
    height Q = height B := by
  rw [← spaceHeight_realRowSpace hQ, h, spaceHeight_realRowSpace hB]

/-- Euclidean distance in the coefficient coordinates of the manuscript. -/
def coefficientDist (v : Fin p → ℝ) (V : Submodule ℝ (Fin p → ℝ)) : ℝ :=
  let E := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  Metric.infDist (E v) (V.map E.toLinearMap : Set (EuclideanSpace ℝ (Fin p)))

theorem coefficientDist_le_iff (v : Fin p → ℝ) (V : Submodule ℝ (Fin p → ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    coefficientDist v V ≤ r ↔ ∃ x ∈ V, (∑ i, (v i - x i) ^ 2) ≤ r ^ 2 := by
  let E := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  let U := V.map E.toLinearMap
  have hd (x : Fin p → ℝ) : dist (E v) (E x) ≤ r ↔ ∑ i, (v i - x i) ^ 2 ≤ r ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, and_iff_right hr]
    simp only [Real.dist_eq, sq_abs]
    rfl
  change Metric.infDist (E v) (U : Set (EuclideanSpace ℝ (Fin p))) ≤ r ↔ _
  constructor
  · intro h
    obtain ⟨y, ⟨x, hx, rfl⟩, he⟩ := U.closed_of_finiteDimensional.exists_infDist_eq_dist
      ⟨0, U.zero_mem⟩ (E v)
    exact ⟨x, hx, (hd x).mp (he.ge.trans h)⟩
  · rintro ⟨x, hx, h⟩
    exact (Metric.infDist_le_dist_of_mem (show E x ∈ (U : Set _) from ⟨x, hx, rfl⟩)).trans
      ((hd x).mpr h)

theorem admissible_iff_coefficientDist {Q : Matrix (Fin e) (Fin p) ℤ} {v : Fin p → ℝ}
    {r : ℝ} (hr : 0 ≤ r) :
    Admissible Q v r ↔ Function.Surjective Q.mulVec ∧ coefficientDist v (realRowSpace Q) ≤ r := by
  rw [admissible_iff, coefficientDist_le_iff _ _ hr]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, ⟨y, rfl⟩, hy⟩
  · rintro ⟨x, ⟨y, rfl⟩, hx⟩
    exact ⟨y, hx⟩

/-- The matrix profile is exactly the minimum over rational subspaces
at Euclidean distance at most `r`, using the intrinsic lattice height. -/
theorem profile_isLeast {W r : ℝ} (hW : 1 < W) (v : Fin p → ℝ) (hr : 0 ≤ r) :
    IsLeast {c : ℝ | ∃ V : Submodule ℝ (Fin p → ℝ), RationalSpan V ∧
      coefficientDist v V ≤ r ∧ c = Real.logb W (spaceHeight V) + 3 / 100 * (finrank ℝ V : ℝ)}
      (profile W v r) := by
  constructor
  · obtain ⟨e, Q, ha, hc⟩ := profile_attained (v := v) (r := r) hW
    refine ⟨realRowSpace Q, realRowSpace_rational Q, ((admissible_iff_coefficientDist hr).mp ha).2,
      ?_⟩
    rw [spaceHeight_realRowSpace ha.1, finrank_realRowSpace ha.1, hc]
  · rintro _ ⟨V, hv, hd, rfl⟩
    obtain ⟨e, Q, hQ, _, hV, _⟩ := rational_space V hv
    have heq : V = realRowSpace Q := Submodule.ext hV
    rw [heq] at hd ⊢
    rw [spaceHeight_realRowSpace hQ, finrank_realRowSpace hQ]
    exact profile_le hW ((admissible_iff_coefficientDist hr).mpr ⟨hQ, hd⟩)

/-- The empty lattice basis has unit height. -/
@[simp] theorem spaceHeight_bot : spaceHeight (⊥ : Submodule ℝ (Fin p → ℝ)) = 1 := by
  let Q : Matrix (Fin 0) (Fin p) ℤ := 0
  have hinj : Function.Injective Qᵀ.mulVec := fun _ _ _ => Subsingleton.elim _ _
  have h : ∀ z : Fin p → ℤ, realVec z ∈ (⊥ : Submodule ℝ (Fin p → ℝ)) ↔
      ∃ a, Qᵀ *ᵥ a = z := by
    intro z
    rw [mem_bot]
    constructor
    · intro hz
      have : z = 0 := realVec_inj (hz.trans realVec_zero.symm)
      exact ⟨0, by rw [mulVec_zero, this]⟩
    · rintro ⟨a, rfl⟩
      rw [Subsingleton.elim a 0, mulVec_zero, realVec_zero]
  rw [spaceHeight_eq_of_basis hinj h, height, det_isEmpty]
  simp

@[simp] theorem spaceHeight_top : spaceHeight (⊤ : Submodule ℝ (Fin p → ℝ)) = 1 := by
  have h : realRowSpace (1 : Matrix (Fin p) (Fin p) ℤ) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_realRowSpace (fun x => ⟨x, one_mulVec _⟩), finrank_pi, Fintype.card_fin]
  rw [← h, spaceHeight_realRowSpace (fun x => ⟨x, one_mulVec _⟩), height_one]

/-- Clear the denominators of one vector by a nonzero scalar. -/
private theorem clear_denominators (q : Fin p → ℚ) :
    ∃ (d : ℝ) (z : Fin p → ℤ), d ≠ 0 ∧ realVec z = d • (fun i => (q i : ℝ)) := by
  let D := ∏ i, (q i).den
  have hd : 0 < D := Finset.prod_pos fun i _ => Rat.den_pos _
  have hdiv (i : Fin p) : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose m hm using hdiv
  refine ⟨D, fun i => (q i).num * (m i : ℤ), (Nat.cast_pos.mpr hd).ne', ?_⟩
  funext i
  have hn : ((q i).den : ℝ) ≠ 0 := (Nat.cast_pos.mpr (q i).den_pos).ne'
  simp only [realVec, Pi.smul_apply, smul_eq_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  rw [hm i, Nat.cast_mul, mul_comm ((q i).den : ℝ) (m i : ℝ), mul_assoc,
    mul_div_cancel₀ _ hn, mul_comm]

/-- Spanning by integral vectors is equivalent to having a real basis
with rational coordinates, as in the definition of the profile. -/
theorem rationalSpan_iff_rational_basis (V : Submodule ℝ (Fin p → ℝ)) :
    RationalSpan V ↔ ∃ (e : ℕ) (b : Fin e → Fin p → ℚ),
      LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧
      V = span ℝ (Set.range (fun i j => (b i j : ℝ))) := by
  constructor
  · intro hv
    obtain ⟨e, Q, _, he, hV, _⟩ := rational_space V hv
    have heq : V = realRowSpace Q := Submodule.ext hV
    have hspan : V = span ℝ (Set.range (fun i j => ((Q i j : ℚ) : ℝ))) := by
      rw [heq, realRowSpace, range_toLin', Matrix.col_transpose]
      simp only [Rat.cast_intCast]
      rfl
    refine ⟨e, fun i j => (Q i j : ℚ), ?_, hspan⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hspan, Fintype.card_fin]
    exact he
  · rintro ⟨e, b, _, rfl⟩
    choose d z hd hz using fun i => clear_denominators (b i)
    refine ⟨Set.range z, span_eq_span ?_ ?_⟩
    · rintro _ ⟨i, rfl⟩
      have h := Submodule.smul_mem (span ℝ (realVec '' Set.range z)) (d i)⁻¹
        (subset_span (Set.mem_image_of_mem realVec (Set.mem_range_self i)))
      rw [hz i, inv_smul_smul₀ (hd i)] at h
      exact h
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hz i]
      exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))

end SmoothedSDP.Lattice
