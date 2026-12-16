import SmoothedSDP.MacaulayEntries

/-!
# The leading coefficient of the elimination determinant

The deformation matrix has no nonzero off-diagonal entry outside the
block from interior rows to exterior columns. Thus only the identity
permutation contributes to its determinant.
-/

noncomputable section
namespace SmoothedSDP.Macaulay
open Finset Matrix

variable {m : ℕ} {R : Type} [CommRing R]

private theorem T_outside (D : ℕ) (R : Type) [CommRing R] (a b : Index m D)
    (h : ∃ i, D ≤ a.val i) (hne : b ≠ a) : T D R a b = 0 := by
  rw [T, Matrix.of_apply, if_pos h, if_neg hne]

private theorem T_inside (D : ℕ) (R : Type) [CommRing R] (a b : Index m D)
    (h : ¬∃ i, D ≤ b.val i) (hne : b ≠ a) : T D R a b = 0 := by
  have hn (i : Fin m) : a.val + Finsupp.single i (D + 1) ≠ b.val := by
    intro he
    refine h ⟨i, ?_⟩
    rw [← he, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  simp only [T, Matrix.of_apply, if_neg hne, if_neg (hn _), sum_const_zero, add_zero, ite_self]

theorem det_T (m D : ℕ) (R : Type) [CommRing R] :
    (T (m := m) D R).det = ∏ a : Index m D, T D R a a := by
  rw [Matrix.det_apply', sum_eq_single (1 : Equiv.Perm (Index m D))]
  · simp
  · intro σ _ hσ
    have hm : ∃ i, σ i ≠ i := by
      by_contra! he
      exact hσ (Equiv.ext he)
    obtain ⟨i, hi⟩ := hm
    by_cases h : ∃ j, D ≤ i.val j
    · have hn : σ.symm i ≠ i := fun e => hi ((congrArg σ e.symm).trans (σ.apply_symm_apply i))
      rw [prod_eq_zero (mem_univ (σ.symm i)), mul_zero]
      rw [σ.apply_symm_apply]
      exact T_outside D R _ _ h hn
    · rw [prod_eq_zero (mem_univ i), mul_zero]
      exact T_inside D R _ _ h (Ne.symm hi)
  · exact fun h => (h (mem_univ _)).elim

theorem det_T_ne_zero (m D : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] :
    (T (m := m) D R).det ≠ 0 := by
  rw [det_T]
  refine prod_ne_zero_iff.mpr fun a _ => ?_
  rw [T_diag]
  split
  · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
  · exact one_ne_zero

variable (D : ℕ) (H : MvPolynomial (Fin m) R)

private theorem pencil_eq : P D H =
    ((Polynomial.X : Polynomial R) • (-(T (m := m) D R)).map Polynomial.C +
      (L D H).map Polynomial.C).det := by
  rw [P, Matrix.map_neg Polynomial.C (map_neg _), smul_neg, sub_eq_add_neg]
  exact congrArg Matrix.det (add_comm _ _)

theorem P_coeff_top :
    (P D H).coeff (Fintype.card (Index m D)) = (-(T (m := m) D R)).det := by
  rw [pencil_eq, Polynomial.coeff_det_X_add_C_card]

theorem P_degree_le : (P D H).natDegree ≤ Fintype.card (Index m D) := by
  rw [pencil_eq]
  exact Polynomial.natDegree_det_X_add_C_le _ _

theorem P_coeff_top_ne_zero [IsDomain R] [CharZero R] :
    (P D H).coeff (Fintype.card (Index m D)) ≠ 0 := by
  rw [P_coeff_top, Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (det_T_ne_zero m D R)

theorem P_ne_zero [IsDomain R] [CharZero R] : P D H ≠ 0 := by
  intro he
  exact P_coeff_top_ne_zero D H (by rw [he, Polynomial.coeff_zero])

theorem P_degree [IsDomain R] [CharZero R] :
    (P D H).natDegree = Fintype.card (Index m D) :=
  le_antisymm (P_degree_le D H) (Polynomial.le_natDegree_of_ne_zero (P_coeff_top_ne_zero D H))

end SmoothedSDP.Macaulay
