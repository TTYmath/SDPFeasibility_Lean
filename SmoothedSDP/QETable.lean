import SmoothedSDP.QEInput

/-!
# Finite integer computation of the dual coefficient table

The same index type is used for determinant samples and for the exponents
in a dense coefficient array. Starting with the unit polynomial at each
sample, one layer multiplies by one cleared linear factor. Only the current
exponent and its predecessor are read. The layer order can be arbitrary.
-/

noncomputable section
namespace SmoothedSDP.QE
open Finset MvPolynomial DualGrid

variable {n m : ℕ}

abbrev Point (n m : ℕ) := Fin (m + 1) → Fin (n + 1)
abbrev Layer (n m : ℕ) := Σ _ : Fin (m + 1), Fin (n + 1)

def layers (y : Point n m) : Finset (Layer n m) :=
  univ.sigma fun i => univ.erase (y i)

theorem layer_count (y : Point n m) : (layers y).card = (m + 1) * n := by
  simp [layers, card_sigma]

def linear (y : Point n m) (l : Layer n m) : MvPolynomial (Fin (m + 1)) ℤ :=
  C ((n.factorial : ℤ) / ((y l.1).val - l.2.val : ℤ)) *
    (X l.1 - C (l.2.val : ℤ))

def cell (y : Point n m) (S : Finset (Layer n m)) (a : Fin (m + 1) →₀ ℕ) : ℤ :=
  coeff a (∏ l ∈ S, linear y l)

theorem cell_start (y : Point n m) (a : Fin (m + 1) →₀ ℕ) :
    cell y ∅ a = if a = 0 then 1 else 0 := by simp [cell, coeff_one, eq_comm]

theorem cell_step (y : Point n m) (S : Finset (Layer n m)) (l : Layer n m)
    (hl : l ∉ S) (a : Fin (m + 1) →₀ ℕ) :
    cell y (insert l S) a =
      ((n.factorial : ℤ) / ((y l.1).val - l.2.val : ℤ)) *
        ((if l.1 ∈ a.support then cell y S (a - Finsupp.single l.1 1) else 0)
          - l.2.val * cell y S a) := by
  unfold cell
  rw [prod_insert hl, linear, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_X_mul',
    coeff_C_mul]

def InBox (n : ℕ) (a : Fin (m + 1) →₀ ℕ) : Prop := ∀ i, a i ≤ n

theorem InBox.pred {a : Fin (m + 1) →₀ ℕ} (ha : InBox n a) (i) :
    InBox n (a - Finsupp.single i 1) := fun j => by
  rw [Finsupp.tsub_apply]
  exact (Nat.sub_le _ _).trans (ha j)

def exponent (p : Point n m) : Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (p i).val

theorem InBox.index {a : Fin (m + 1) →₀ ℕ} (ha : InBox n a) :
    ∃ p : Point n m, exponent p = a := by
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, ?_⟩
  ext i
  simp [exponent]

theorem cell_last (y : Point n m) (a : Fin (m + 1) →₀ ℕ) :
    cell y (layers y) a = coeff a (∏ i, factorInt i (y i)) := by
  rw [cell, layers, prod_sigma]
  rfl

/-- Every intermediate layer, including an arbitrary partial product. -/
theorem cell_bound (y : Point n m) (S : Finset (Layer n m)) (a : Fin (m + 1) →₀ ℕ) :
    |cell y S a| ≤ (2 : ℤ) ^ ((n ^ 2 + n) * S.card) := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    rw [cell_start]
    split <;> simp
  | @insert l S hl ih =>
    let B : ℤ := 2 ^ ((n ^ 2 + n) * S.card)
    have he : |(n.factorial : ℤ) / ((y l.1).val - l.2.val : ℤ)| ≤ (n.factorial : ℤ) := by
      rw [← Int.natCast_natAbs]
      have ht := Int.natAbs_ediv_le_natAbs (n.factorial : ℤ) ((y l.1).val - l.2.val : ℤ)
      rw [Int.natAbs_natCast] at ht
      exact_mod_cast ht
    have hv : (l.2.val : ℤ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ l.2.isLt)
    have hf : n.factorial ≤ 2 ^ (n ^ 2) := by
      rw [sq, pow_mul]
      exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    have hm : (n.factorial : ℤ) * (n + 1) ≤ (2 : ℤ) ^ (n ^ 2 + n) := by
      rw [pow_add]
      exact_mod_cast Nat.mul_le_mul hf (Nat.lt_two_pow_self (n := n))
    rw [cell_step _ _ _ hl, abs_mul, card_insert_of_notMem hl, mul_add, mul_one, add_comm
      ((n ^ 2 + n) * S.card), pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (show 0 ≤ B by unfold B; positivity))
    rw [mul_assoc]
    refine mul_le_mul he ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), add_mul, one_mul, add_comm _ B]
    refine add_le_add ?_ (mul_le_mul hv (ih a) (abs_nonneg _) (by positivity))
    split
    · exact ih _
    · rw [abs_zero]; unfold B; positivity

def matrixAt (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m) (y : Point n m) :=
  dualSampleInt A₀ X (ℓ := 0) (fun _ _ => ⟨0, by decide⟩) (fun i => y i.succ) (y 0)

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m)

theorem matrixAt_entry (y : Point n m) (i j : Fin n) :
    matrixAt A₀ X y i j = (dualDen A₀ X : ℤ) * (if i = j then ((y 0).val : ℤ) else 0) +
      (dualInteger (dualDen A₀ X) (A₀ i j) +
        ∑ l, ((y l.succ).val : ℤ) * dualInteger (dualDen A₀ X) (X l i j)) := by
  simp [matrixAt, dualSampleInt, perturbedRat]

def accumulate (S : Finset (Point n m)) (a : Fin (m + 1) →₀ ℕ) : ℤ :=
  ∑ y ∈ S, (matrixAt A₀ X y).det * cell y (layers y) a

theorem accumulate_step (S : Finset (Point n m)) (y : Point n m) (hy : y ∉ S)
    (a : Fin (m + 1) →₀ ℕ) :
    accumulate A₀ X (insert y S) a =
      (matrixAt A₀ X y).det * cell y (layers y) a + accumulate A₀ X S a :=
  sum_insert hy

theorem table_entry (j : Fin n) (a : Fin m →₀ ℕ) :
    coeff a (dualSystem A₀ X j) = accumulate A₀ X univ (Finsupp.cons j.val a) := by
  rw [dualSystem, recoveredInt, coefficientInt, finSuccEquiv_coeff_coeff, coeff_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coeff_C_mul, cell_last]
  rfl

/-- Reading off the dense coefficient array suffices, including when the
input polynomial vanishes outside a much smaller total-degree simplex. -/
theorem table_complete (j : Fin n) (a : Fin m →₀ ℕ) (ha : coeff a (dualSystem A₀ X j) ≠ 0) :
    ∃ p : Point n m, exponent p = Finsupp.cons j.val a ∧
      coeff a (dualSystem A₀ X j) = accumulate A₀ X univ (exponent p) := by
  have hdeg : (dualSystem A₀ X j).totalDegree ≤ n - j.val :=
    recoveredInt_degree _ _ _ _
  have hbox : InBox n (Finsupp.cons j.val a) := by
    intro i
    cases i using Fin.cases with
    | zero => rw [Finsupp.cons_zero]; exact j.isLt.le
    | succ k =>
      rw [Finsupp.cons_succ]
      exact (le_degreeOf_of_mem_support k (mem_support_iff.mpr ha)).trans
        ((degreeOf_le_totalDegree _ _).trans (hdeg.trans (Nat.sub_le _ _)))
  obtain ⟨p,hp⟩ := hbox.index
  exact ⟨p,hp,hp.symm ▸ table_entry A₀ X j a⟩

end SmoothedSDP.QE
