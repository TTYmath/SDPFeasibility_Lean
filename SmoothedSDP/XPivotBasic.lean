import SmoothedSDP.PivotLDL
import SmoothedSDP.PivotInverse

/-!
# Simultaneous triangular and harmonic coordinates

Fix one greedy order for the whole positive definite matrix. Projecting a
coordinate vector off the first r coordinates leaves the triangular
coordinates of the tail unchanged. The projection does not require knowing
the order within the discarded prefix.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset

variable {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}

/-- The columns of U are dual to the pivot columns of L. Both matrices
have rows in the original coordinates and columns in the pivot order. -/
structure XPivot (H : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) where
  pd : H.PosDef
  greedy : LargestPivots H σ
  L : Matrix (Fin n) (Fin n) ℝ
  U : Matrix (Fin n) (Fin n) ℝ
  factor : H = L * diagonal (pivotValue H σ) * Lᵀ
  diag : ∀ i, L (σ i) i = 1
  upper : ∀ i j, i < j → L (σ i) j = 0
  lbound : ∀ i j, |L i j| ≤ 1
  lu : L * Uᵀ = 1
  ul : Uᵀ * L = 1
  ubound : ∀ i j, |U i j| ≤ (2 : ℝ) ^ n

def XPivot.of_greedy (hp : H.PosDef) (ho : LargestPivots H σ) : XPivot H σ := by
  apply Classical.choice
  obtain ⟨L, hf, hd, hu, hb, _⟩ := pivot_ldl hp ho
  obtain ⟨M, hL, hM, hm⟩ := pivot_inverse hd hu hb
  exact ⟨⟨hp, ho, L, Mᵀ, hf, hd, hu, hb, hL, hM, fun i j => hm j i⟩⟩

theorem exists_xpivot (hp : H.PosDef) : ∃ σ, Nonempty (XPivot H σ) := by
  obtain ⟨σ, ho⟩ := exists_largest_pivots hp
  exact ⟨σ, ⟨XPivot.of_greedy hp ho⟩⟩

/-- Any enumeration of the first r pivot indices. -/
def IsPivotPrefix (σ : Equiv.Perm (Fin n)) (u : Fin r ↪ Fin n) : Prop :=
  ∀ i : Fin n, σ i ∈ Set.range u ↔ i.val < r

def orderedPrefix (σ : Equiv.Perm (Fin n)) (r : ℕ) (hr : r ≤ n) : Fin r ↪ Fin n :=
  ⟨«prefix» σ r hr, prefix_injective _ _ _⟩

theorem orderedPrefix_spec (σ : Equiv.Perm (Fin n)) (r : ℕ) (hr : r ≤ n) :
    IsPivotPrefix σ (orderedPrefix σ r hr) := by
  intro i
  constructor
  · rintro ⟨l, h⟩
    have he : Fin.castLE hr l = i := σ.injective h
    exact he ▸ l.isLt
  · exact fun h => ⟨⟨i.val, h⟩, rfl⟩

/-- Extend a unit coordinate on the remaining indices by solving the
homogeneous equations on a principal block. -/
def harmonicColumn (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r ↪ Fin n) (b : Fin n) :=
  Pi.single b (1 : ℝ) - scatter u ((H.submatrix u u)⁻¹ *ᵥ crossColumn H u b)

namespace XPivot

variable (P : XPivot H σ) {u : Fin r ↪ Fin n}

theorem dual : P.U * P.Lᵀ = 1 := by
  rw [← transpose_transpose P.U, ← transpose_mul, P.lu, transpose_one]

include P in
theorem pivot_pos (i : Fin n) : 0 < pivotValue H σ i := pivotValue_pos P.pd _ i

include P in
theorem harmonic_mul (u : Fin r ↪ Fin n) (b a : Fin n) :
    (H *ᵥ harmonicColumn H u b) a = pivotResidual H u a b := by
  have hrow : (H.submatrix id u).row a = crossColumn H u a :=
    funext fun k => (isHermitian_iff_isSymm.mp P.pd.isHermitian).apply (u k) a
  rw [harmonicColumn, mulVec_sub, mulVec_single_one, mulVec_scatter, Pi.sub_apply]
  change H a b - (H.submatrix id u).row a ⬝ᵥ _ = _
  rw [hrow]
  rfl

theorem residual_coordinates (u : Fin r ↪ Fin n) (a b : Fin n) :
    pivotResidual H u a b =
      ∑ l, P.L a l * pivotValue H σ l * (P.Lᵀ *ᵥ harmonicColumn H u b) l := by
  rw [← P.harmonic_mul]
  conv_lhs => arg 1; rw [P.factor]
  rw [← mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_diagonal]

/-- The coordinates before r vanish by forward substitution. -/
theorem coordinates_zero (hu : IsPivotPrefix σ u) (b l : Fin n) :
    l.val < r → (P.Lᵀ *ᵥ harmonicColumn H u b) l = 0 := by
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    obtain ⟨j, hj⟩ := (hu l).mpr hl
    have hz := pivotResidual_zero P.pd u.injective j b
    rw [hj, P.residual_coordinates, sum_eq_single_of_mem l (mem_univ _) ?_, P.diag,
      one_mul] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (P.pivot_pos l).ne'
    · intro a _ ha
      rcases lt_or_gt_of_ne ha with ha | ha
      · rw [ih a ha ((Fin.val_strictMono ha).trans hl), mul_zero]
      · rw [P.upper l a ha, zero_mul, zero_mul]

/-- Changing the first r entries leaves the other triangular coordinates unchanged. -/
theorem coordinates_tail (hu : IsPivotPrefix σ u) (b l : Fin n) (hl : r ≤ l.val) :
    (P.Lᵀ *ᵥ harmonicColumn H u b) l = P.L b l := by
  have hz (z : Fin r → ℝ) : (P.Lᵀ.submatrix id u *ᵥ z) l = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨k, hk⟩ := σ.surjective (u i)
    have hkl : k < l := ((hu k).mp ⟨i, hk.symm⟩).trans_le hl
    change P.L (u i) l * z i = 0
    rw [← hk, P.upper k l hkl, zero_mul]
  rw [harmonicColumn, mulVec_sub, mulVec_single_one, mulVec_scatter, Pi.sub_apply, hz, sub_zero]
  rfl

/-- Only the set of preceding indices, not their order, enters this formula. -/
theorem harmonic (j : Fin n) {u : Fin j.val ↪ Fin n} (hu : IsPivotPrefix σ u) :
    P.U.col j = harmonicColumn H u (σ j) := by
  have h : P.Lᵀ *ᵥ harmonicColumn H u (σ j) = Pi.single j 1 := by
    funext l
    rw [Pi.single_apply]
    rcases lt_trichotomy l j with hl | rfl | hl
    · rw [P.coordinates_zero hu _ l hl, if_neg hl.ne]
    · rw [P.coordinates_tail hu _ _ le_rfl, P.diag, if_pos rfl]
    · rw [P.coordinates_tail hu _ _ hl.le, P.upper _ _ hl, if_neg hl.ne']
  rw [← P.U.mulVec_single_one, ← h, mulVec_mulVec, P.dual, one_mulVec]

theorem U_tail (i j : Fin n) (h : j ≤ i) :
    P.U (σ i) j = if i = j then 1 else 0 := by
  have hu := orderedPrefix_spec σ j.val j.isLt.le
  have hi : σ i ∉ Set.range (orderedPrefix σ j.val j.isLt.le) :=
    fun hi => (not_lt_of_ge h) ((hu i).mp hi)
  change P.U.col j (σ i) = _
  rw [P.harmonic j hu, harmonicColumn, Pi.sub_apply, scatter, Function.extend_apply' _ _ _ hi,
    Pi.zero_apply, sub_zero, Pi.single_apply]
  simp only [σ.injective.eq_iff]

theorem U_equations (i j : Fin n) (h : i < j) : (H *ᵥ P.U.col j) (σ i) = 0 := by
  have hu := orderedPrefix_spec σ j.val j.isLt.le
  rw [P.harmonic j hu, P.harmonic_mul]
  exact pivotResidual_zero P.pd (orderedPrefix σ j.val j.isLt.le).injective
    ⟨i.val, h⟩ (σ j)

end XPivot
end SmoothedSDP.Lattice
