import SmoothedSDP.MacaulayMatrix

/-!
# Support and coefficient bounds for the elimination matrix

Every nonzero entry in the constant part is a single coefficient of H
multiplied by an exponent, or by one. The support bound ensures that no
row is truncated by the choice of column set.
-/

noncomputable section
namespace SmoothedSDP.Macaulay
open MvPolynomial Finset

variable {m : ℕ} {R : Type} [CommRing R]

theorem coeff_pderiv (i : Fin m) (b : Fin m →₀ ℕ) (H : MvPolynomial (Fin m) R) :
    coeff b (pderiv i H) = ((b i + 1 : ℕ) : R) * coeff (b + Finsupp.single i 1) H := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial u r =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : u = b + Finsupp.single i 1
    · subst u
      rw [add_tsub_cancel_right, if_pos rfl, if_pos rfl, Finsupp.add_apply,
        Finsupp.single_eq_same, mul_comm]
    rw [if_neg h, mul_zero]
    split
    · next he =>
      have hu : u i = 0 := by
        by_contra hne
        exact h ((Finsupp.sub_add_single_one_cancel hne).symm.trans
          (congrArg (· + Finsupp.single i 1) he))
      rw [hu, Nat.cast_zero, mul_zero]
    · rfl

theorem inside_degree (D : ℕ) (a : Index m D) (h : ¬∃ i, D ≤ a.val i) :
    a.val.degree ≤ m * D := by
  rw [Finsupp.degree_eq_sum]
  refine le_trans (sum_le_sum (g := fun _ => D) (fun i _ => ?_)) ?_
  · exact (lt_of_not_ge (fun hi => h ⟨i,hi⟩)).le
  · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem row_coeff (D : ℕ) (H : MvPolynomial (Fin m) R) (hdeg : H.totalDegree ≤ D)
    (a : Index m D) (b : Fin m →₀ ℕ) (hb : coeff b (row D H a) ≠ 0) :
    b.degree ≤ m * D + D + 1 ∧
      ∃ n : ℕ, n ≤ D + 1 ∧ ∃ u ∈ H.support, coeff b (row D H a) = (n : R) * coeff u H := by
  by_cases h : ∃ i, D ≤ a.val i
  · let i := h.choose
    let s := a.val - Finsupp.single i D
    have hsa : s + Finsupp.single i D = a.val :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h.choose_spec)
    have hsd : s.degree + D = a.val.degree := by
      simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hsa
    have hcoef : coeff b (row D H a) = if s ≤ b then coeff (b - s) (pderiv i H) else 0 := by
      rw [row, dif_pos h, coeff_monomial_mul', one_mul]
    have hs : s ≤ b := by
      by_contra hn
      exact hb (hcoef.trans (if_neg hn))
    rw [if_pos hs, coeff_pderiv] at hcoef
    let u := b - s + Finsupp.single i 1
    have hu : u ∈ H.support := mem_support_iff.mpr fun he => hb
      (hcoef.trans (mul_eq_zero_of_right _ he))
    have hud : u.degree ≤ D := (le_totalDegree hu).trans hdeg
    have hn : (b - s) i + 1 ≤ D := by
      have hw := (Finsupp.le_degree i u).trans hud
      rwa [show u i = (b - s) i + 1 by simp [u]] at hw
    refine ⟨?_, _, hn.trans (Nat.le_succ _), u, hu, hcoef⟩
    have hbd : (b - s).degree + s.degree = b.degree := by
      rw [← map_add, tsub_add_cancel_of_le hs]
    simp only [u, map_add, Finsupp.degree_single] at hud
    have := a.property
    omega
  · have hcoef : coeff b (row D H a) = if a.val ≤ b then coeff (b - a.val) H else 0 := by
      rw [row, dif_neg h, coeff_monomial_mul', one_mul]
    have hs : a.val ≤ b := by
      by_contra hn
      exact hb (hcoef.trans (if_neg hn))
    rw [if_pos hs] at hcoef
    have hu : b - a.val ∈ H.support := mem_support_iff.mpr fun he => hb (hcoef.trans he)
    refine ⟨?_, 1, Nat.succ_pos _, b - a.val, hu, by rw [Nat.cast_one, one_mul, hcoef]⟩
    have hbd : (b - a.val).degree + a.val.degree = b.degree := by
      rw [← map_add, tsub_add_cancel_of_le hs]
    have hud : (b - a.val).degree ≤ D := (le_totalDegree hu).trans hdeg
    have := inside_degree D a h
    omega

theorem L_cases (D : ℕ) (H : MvPolynomial (Fin m) R) (hdeg : H.totalDegree ≤ D)
    (a b : Index m D) :
    L D H a b = 0 ∨ ∃ n : ℕ, n ≤ D + 1 ∧ ∃ u ∈ H.support,
      L D H a b = (n : R) * coeff u H := by
  by_cases h : L D H a b = 0
  · exact Or.inl h
  · exact Or.inr (row_coeff D H hdeg a b.val h).2

theorem no_loop (D : ℕ) (a : Index m D) (i : Fin m) :
    a.val + Finsupp.single i (D + 1) ≠ a.val := by
  intro h
  have h' := congrArg (fun u : Fin m →₀ ℕ => u i) h
  simp at h'

theorem T_diag (D : ℕ) (R : Type) [CommRing R] (a : Index m D) :
    T D R a a = if ∃ i, D ≤ a.val i then ((D + 1 : ℕ) : R) else 1 := by
  simp [T]

theorem T_cases (D : ℕ) (R : Type) [CommRing R] (a b : Index m D) :
    ∃ n : ℕ, n ≤ D + 1 ∧ T D R a b = (n : R) := by
  by_cases h : b = a
  · subst b
    rw [T_diag]
    split
    · exact ⟨D + 1, le_rfl, rfl⟩
    · exact ⟨1, Nat.succ_pos _, Nat.cast_one.symm⟩
  simp only [T, Matrix.of_apply, if_neg h, zero_add]
  split
  · exact ⟨0, Nat.zero_le _, Nat.cast_zero.symm⟩
  by_cases he : ∃ i, a.val + Finsupp.single i (D + 1) = b.val
  · obtain ⟨i,hi⟩ := he
    refine ⟨1, Nat.succ_pos _, ?_⟩
    rw [sum_eq_single i, if_pos hi, Nat.cast_one]
    · intro j _ hj
      exact if_neg (fun hh => hj (Finsupp.single_left_injective (Nat.succ_ne_zero _)
        (add_left_cancel (hh.trans hi.symm))))
    · exact fun h => (h (mem_univ _)).elim
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.cast_zero]
    exact sum_eq_zero fun i _ => if_neg fun hi => he ⟨i,hi⟩

end SmoothedSDP.Macaulay
