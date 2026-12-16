import SmoothedSDP.PivotOrder
import SmoothedSDP.CoreCounts

/-!
# A bounded right inverse for the pivot measurements

Positions in the core are indexed *after* applying the pivot permutation.
Reflect the prescribed lower entries and put zeros everywhere else before
undoing the congruence.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset

variable {n r : ℕ} {L M : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}

/-- Lower triangular positions in the first r columns, in pivot order. -/
abbrev Core (n r : ℕ) := {p : Fin n × Fin n // p.2.val < r ∧ p.2 ≤ p.1}

private def coreIndex (p : Core n r) : Fin (triangleDim n) :=
  Fintype.equivFin _ s(p.val.1,p.val.2)

private theorem coreIndex_injective : Function.Injective (@coreIndex n r) := by
  rintro ⟨⟨i,j⟩,_,hji⟩ ⟨⟨k,l⟩,_,hlk⟩ h
  have he : s(i,j) = s(k,l) := (Fintype.equivFin _).injective h
  apply Subtype.ext
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Prod.ext (le_antisymm hlk hji) (le_antisymm hji hlk)

/-- These ordered representatives count the same positions as the
unordered pairs meeting the retained prefix. -/
theorem card_Core (hr : r ≤ n) : Fintype.card (Core n r) = coreSize n r := by
  let stage := fun k : Fin (triangleDim n) =>
    Sym2.lift ⟨fun i j : Fin n => min i.val j.val, fun _ _ => min_comm _ _⟩
      ((Fintype.equivFin _).symm k)
  have hs (i j : Fin n) : stage (Fintype.equivFin _ s(i,j)) = min i.val j.val := by
    simp [stage]
  have he : (univ.image (@coreIndex n r)) = univ.filter (fun j => stage j < r) := by
    ext k
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨⟨i,j⟩,hj,hji⟩,rfl⟩
      exact (hs i j).trans_lt ((min_le_right _ _).trans_lt hj)
    · obtain ⟨c,rfl⟩ := (Fintype.equivFin (Sym2 (Fin n))).surjective k
      induction c using Sym2.ind with
      | _ i j =>
        rw [hs]
        intro h
        rcases le_total j i with hji | hij
        · rw [min_eq_right (show j.val ≤ i.val from hji)] at h
          exact ⟨⟨(i,j),h,hji⟩,rfl⟩
        · rw [min_eq_left (show i.val ≤ j.val from hij)] at h
          exact ⟨⟨(j,i),h,hij⟩,congrArg (Fintype.equivFin _) Sym2.eq_swap⟩
  have hc := core_card (i := r) (Equiv.refl _) stage hr (fun i j => by
    rw [hs, min_lt_iff]
    rfl)
  rw [← he, card_image_of_injective _ coreIndex_injective, card_univ] at hc
  exact hc

/-- Map a symmetric input to the prescribed pivot positions. -/
def coreMap (r : ℕ) (L S : Matrix (Fin n) (Fin n) ℝ) (p : Core n r) : ℝ :=
  (Lᵀ * S * L) p.val.1 p.val.2

/-- Symmetric extension by zero from the lower triangular core. -/
def coreExtend (v : Core n r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : (min i j).val < r then v ⟨(max i j, min i j), h, min_le_max⟩ else 0

theorem coreExtend_symm (v : Core n r → ℝ) : (coreExtend v).IsSymm := by
  ext i j
  simp only [transpose_apply, coreExtend, Matrix.of_apply, min_comm j i, max_comm j i]

theorem coreExtend_core (v : Core n r → ℝ) (p : Core n r) :
    coreExtend v p.val.1 p.val.2 = v p := by
  unfold coreExtend
  rw [Matrix.of_apply, dif_pos (by rw [min_eq_right p.property.2]; exact p.property.1)]
  apply congrArg v
  exact Subtype.ext (Prod.ext (max_eq_left p.property.2) (min_eq_right p.property.2))

theorem coreExtend_bound (v : Core n r → ℝ) (ha : 0 ≤ a)
    (hv : ∀ p, |v p| ≤ a) (i j : Fin n) : |coreExtend v i j| ≤ a := by
  rw [coreExtend, Matrix.of_apply]
  split
  · exact hv _
  · rwa [abs_zero]


/-- Undo the congruence after extending the core. -/
def coreRight (M : Matrix (Fin n) (Fin n) ℝ) (v : Core n r → ℝ) :=
  Mᵀ * coreExtend v * M

theorem coreRight_symm (M : Matrix (Fin n) (Fin n) ℝ) (v : Core n r → ℝ) :
    (coreRight M v).IsSymm := by
  unfold Matrix.IsSymm coreRight
  rw [transpose_mul, transpose_mul, transpose_transpose, coreExtend_symm v, Matrix.mul_assoc]

theorem coreMap_coreRight (hML : M * L = 1) (v : Core n r → ℝ) :
    coreMap r L (coreRight M v) = v := by
  funext p
  unfold coreMap coreRight
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hML, transpose_one,
    Matrix.one_mul, Matrix.mul_assoc, hML, Matrix.mul_one]
  exact coreExtend_core v p

/-- Entrywise bound for the right inverse in the pivoted basis. -/
theorem coreRight_bound (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ n)
    (v : Core n r → ℝ) (ha : 0 ≤ a) (hv : ∀ p, |v p| ≤ a) (i j : Fin n) :
    |coreRight M v i j| ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) * a := by
  have hfirst (k : Fin n) :
      |(Mᵀ * coreExtend v) i k| ≤ n * ((2 : ℝ) ^ n * a) := by
    rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _l : Fin n, (2 : ℝ) ^ n * a := by
        refine sum_le_sum fun l _ => ?_
        rw [abs_mul, transpose_apply]
        exact mul_le_mul (hM l i) (coreExtend_bound v ha hv l k) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  rw [coreRight, Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin n, (n : ℝ) * (2 ^ n * a) * 2 ^ n := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hfirst k) (hM k j) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, two_mul, pow_add]; ring

/-- Surjectivity onto the core with a controlled symmetric preimage. -/
theorem core_right_inverse (hML : M * L = 1) (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ n)
    (v : Core n r → ℝ) (ha : 0 ≤ a) (hv : ∀ p, |v p| ≤ a) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm ∧ coreMap r L S = v ∧
      ∀ i j, |S i j| ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) * a :=
  ⟨coreRight M v, coreRight_symm M v, coreMap_coreRight hML v, coreRight_bound hM v ha hv⟩

end SmoothedSDP.Lattice
