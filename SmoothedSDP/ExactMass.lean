import SmoothedSDP.MacaulayMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Multiplicative bounds on the weighted sum of absolute coefficients. -/
noncomputable section
namespace SmoothedSDP.Exact
open Finset

class Mass (R : Type) [CommRing R] where
  w : R → ℕ
  zero : w 0 = 0
  one : w 1 ≤ 1
  neg : ∀ a, w (-a) = w a
  add : ∀ a b, w (a + b) ≤ w a + w b
  mul : ∀ a b, w (a * b) ≤ w a * w b

open Mass
attribute [simp] Mass.zero Mass.neg
instance : Mass ℤ := ⟨Int.natAbs,rfl,le_rfl,Int.natAbs_neg,Int.natAbs_add_le,
  fun _ _ => le_of_eq (Int.natAbs_mul _ _)⟩

variable {R ι : Type} [CommRing R] [Mass R]

theorem wSub (a b : R) : w (a-b) ≤ w a + w b := by
  simpa only [sub_eq_add_neg, Mass.neg] using Mass.add a (-b)

theorem wNat (n : ℕ) : w (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (Mass.add _ _).trans (Nat.add_le_add ih Mass.one)

theorem wSum (s : Finset ι) (f : ι → R) : w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (Mass.add _ _).trans (Nat.add_le_add_left ih _)

theorem wProd (s : Finset ι) (f : ι → R) (k : ℕ) (h : ∀ i, w (f i) ≤ k) :
    w (∏ i ∈ s, f i) ≤ k ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Mass.one (R := R))
  | insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact (Mass.mul _ _).trans (Nat.mul_le_mul (h a) ih)

theorem wDet [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (k : ℕ)
    (h : ∀ i j, w (A i j) ≤ k) :
    w A.det ≤ (Fintype.card ι).factorial * k ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine (wSum _ _).trans ?_
  have hr (σ : Equiv.Perm ι) : w ((Equiv.Perm.sign σ : ℤ) : R) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simpa [hs] using (Mass.one (R := R))
  apply le_trans (b := ∑ _σ : Equiv.Perm ι, k ^ Fintype.card ι)
  · refine sum_le_sum fun σ _ => (Mass.mul _ _).trans ?_
    simpa only [one_mul,card_univ] using
      Nat.mul_le_mul (hr σ) (wProd univ (fun i => A (σ i) i) k (fun i => h _ _))
  · simp [Fintype.card_perm]

private theorem sumW {A : Type} [CommRing A] (w : A → ℕ)
    (h0 : w 0 = 0) (ha : ∀ p q, w (p + q) ≤ w p + w q)
    (s : Finset ι) (f : ι → A) : w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (ha _ _).trans (Nat.add_le_add_left ih _)

section
open Polynomial


def uni (p : Polynomial R) := ∑ i ∈ p.support, w (p.coeff i) * 2 ^ i

private theorem uni_zero : uni (0 : Polynomial R) = 0 := by simp [uni]

private theorem uni_add (p q : Polynomial R) : uni (p + q) ≤ uni p + uni q := by
  classical
  let s := p.support ∪ q.support
  have eq (r : Polynomial R) (h : r.support ⊆ s) :
      uni r = ∑ i ∈ s, w (r.coeff i) * 2 ^ i := by
    apply sum_subset h
    intro i _ hi
    simp only [mem_support_iff,not_not] at hi
    simp [hi]
  rw [eq _ support_add,eq p subset_union_left,eq q subset_union_right,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_add, ← add_mul]
  exact Nat.mul_le_mul_right _ (Mass.add _ _)

private theorem uni_mon (i : ℕ) (a : R) :
    uni (monomial i a) ≤ w a * 2 ^ i := by
  unfold uni
  simp only [coeff_monomial, apply_ite w, Mass.zero, ite_mul, zero_mul, sum_ite_eq]
  split <;> simp

instance : Mass (Polynomial R) where
  w := uni
  zero := uni_zero
  one := by
    have h := uni_mon (0 : ℕ) (1 : R)
    simpa using h.trans (by simpa using (Mass.one (R := R)) : _ ≤ 1)
  neg p := by simp [uni]
  add := uni_add
  mul p q := by
    have he : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support,
        monomial (i+j) (p.coeff i * q.coeff j) := by
      conv_lhs => rw [Polynomial.as_sum_support p,Polynomial.as_sum_support q]
      simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
      exact sum_comm
    rw [he]
    refine (sumW _ uni_zero uni_add _ _).trans ?_
    unfold uni at *
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => (sumW _ uni_zero uni_add _ _).trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => (uni_mon _ _).trans ?_
    rw [pow_add, mul_mul_mul_comm (w _) (2^i)]
    exact Nat.mul_le_mul_right _ (Mass.mul _ _)

theorem uni_coeff (p : Polynomial R) (i : ℕ) :
    w (p.coeff i) * 2 ^ i ≤ w p := by
  by_cases hi : i ∈ p.support
  · exact single_le_sum (f := fun j => w (p.coeff j) * 2 ^ j) (fun _ _ => Nat.zero_le _) hi
  · simp only [mem_support_iff,not_not] at hi
    simp [hi]

theorem uni_C (r : R) : w (C r : Polynomial R) ≤ w r := by
  change uni (monomial 0 r) ≤ _
  simpa using uni_mon (0 : ℕ) r

theorem uni_X : w (X : Polynomial R) ≤ 2 := by
  refine (uni_mon 1 (1 : R)).trans ?_
  simpa using Nat.mul_le_mul_right 2 (Mass.one (R := R))

end

section
open MvPolynomial


def multi (p : MvPolynomial ι R) := ∑ i ∈ p.support, w (coeff i p) * 1

private theorem multi_zero : multi (0 : MvPolynomial ι R) = 0 := by simp [multi]

private theorem multi_add (p q : MvPolynomial ι R) : multi (p + q) ≤ multi p + multi q := by
  classical
  let s := p.support ∪ q.support
  have eq (r : MvPolynomial ι R) (h : r.support ⊆ s) :
      multi r = ∑ i ∈ s, w (coeff i r) * 1 := by
    apply sum_subset h
    intro i _ hi
    simp only [mem_support_iff,not_not] at hi
    simp [hi]
  rw [eq _ support_add,eq p subset_union_left,eq q subset_union_right,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_add, ← add_mul]
  exact Nat.mul_le_mul_right _ (Mass.add _ _)

private theorem multi_mon (i : ι →₀ ℕ) (a : R) :
    multi (monomial i a) ≤ w a * 1 := by
  classical
  unfold multi
  simp only [coeff_monomial, apply_ite w, Mass.zero, ite_mul, zero_mul, sum_ite_eq]
  split <;> simp

instance : Mass (MvPolynomial ι R) where
  w := multi
  zero := multi_zero
  one := by
    have h := multi_mon (0 : ι →₀ ℕ) (1 : R)
    simpa using h.trans (by simpa using (Mass.one (R := R)) : _ ≤ 1)
  neg p := by
    have he (i) : coeff i (-p) = -coeff i p := map_neg (coeffAddMonoidHom i) _
    have hs : (-p).support = p.support := by ext i; simp only [mem_support_iff,he,neg_ne_zero]
    simp only [multi,hs,he,Mass.neg]
  add := multi_add
  mul p q := by
    have he : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support,
        monomial (i+j) (coeff i p * coeff j q) := by
      conv_lhs => rw [MvPolynomial.as_sum p,MvPolynomial.as_sum q]
      simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul]
      exact sum_comm
    rw [he]
    refine (sumW _ multi_zero multi_add _ _).trans ?_
    unfold multi at *
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => (sumW _ multi_zero multi_add _ _).trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => (multi_mon _ _).trans ?_
    simp only [mul_one]; exact Mass.mul _ _

theorem multi_coeff (p : MvPolynomial ι R) (i : ι →₀ ℕ) :
    w (coeff i p) * 1 ≤ w p := by
  by_cases hi : i ∈ p.support
  · exact single_le_sum (f := fun j => w (coeff j p) * 1) (fun _ _ => Nat.zero_le _) hi
  · simp only [mem_support_iff,not_not] at hi
    simp [hi]

theorem multi_C (r : R) : w (C r : MvPolynomial ι R) ≤ w r := by
  change multi (monomial 0 r) ≤ _
  simpa using multi_mon (0 : ι →₀ ℕ) r

theorem multi_X (i : ι) : w (X i : MvPolynomial ι R) ≤ 1 := by
  refine (multi_mon (Finsupp.single i 1) (1 : R)).trans ?_
  simpa using Nat.mul_le_mul_right 1 (Mass.one (R := R))

end

end SmoothedSDP.Exact
