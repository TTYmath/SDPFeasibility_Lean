import SmoothedSDP.MacaulayDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# The elimination equation at critical points

Evaluate the monomials at a common solution to obtain a null vector of
the specialized coefficient matrix. Its constant coordinate is one, so
the argument even works in target rings with zero divisors.
-/

noncomputable section
namespace SmoothedSDP.Macaulay
open Matrix MvPolynomial Finset

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

private def power (x : Fin m → S) (a : Fin m →₀ ℕ) := ∏ i, x i ^ a i

private theorem power_add (x : Fin m → S) (a : Fin m →₀ ℕ) (i : Fin m) (d : ℕ) :
    power x (a + Finsupp.single i d) = power x a * x i ^ d := by
  simp only [power, Finsupp.add_apply, pow_add, prod_mul_distrib]
  rw [← Finsupp.prod_pow (Finsupp.single i d),
    Finsupp.prod_single_index (h := fun j k => x j ^ k) (pow_zero _)]

private theorem eval_L (D : ℕ) (H : MvPolynomial (Fin m) R) (hdeg : H.totalDegree ≤ D)
    (f : R →+* S) (x : Fin m → S) (a : Index m D) :
    ((L D H).map f *ᵥ fun b => power x b.val) a = eval₂ f x (row D H a) := by
  let e : Index m D ↪ (Fin m →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : (row D H a).support ⊆ univ.map e := by
    intro b hb
    have h := (row_coeff D H hdeg a b (mem_support_iff.mp hb)).1
    exact mem_map.mpr ⟨⟨b,h⟩, mem_univ _, rfl⟩
  rw [eval₂_eq', sum_subset hs, sum_map]
  · rfl
  · intro b _ hb
    rw [notMem_support_iff.mp hb, map_zero, zero_mul]

private theorem eval_T_outside (D : ℕ) (f : R →+* S) (x : Fin m → S)
    (a : Index m D) (h : ∃ i, D ≤ a.val i) :
    ((T D R).map f *ᵥ fun b => power x b.val) a = ((D + 1 : ℕ) : S) * power x a.val := by
  simp only [mulVec, dotProduct, Matrix.map_apply, T, Matrix.of_apply, if_pos h, apply_ite f,
    map_zero, map_natCast, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

private theorem eval_T_inside (D : ℕ) (f : R →+* S) (x : Fin m → S)
    (a : Index m D) (h : ¬∃ i, D ≤ a.val i) :
    ((T D R).map f *ᵥ fun b => power x b.val) a =
      power x a.val * (1 + ∑ i, x i ^ (D + 1)) := by
  have hs (i : Fin m) : (∑ b : Index m D,
      (if a.val + Finsupp.single i (D + 1) = b.val then (1 : S) else 0) * power x b.val) =
      power x a.val * x i ^ (D + 1) := by
    let t : Index m D := ⟨a.val + Finsupp.single i (D + 1), by
      rw [map_add, Finsupp.degree_single]
      have := inside_degree D a h
      omega⟩
    have he (b : Index m D) : a.val + Finsupp.single i (D + 1) = b.val ↔ t = b :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [he, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    exact power_add x a.val i _
  simp only [mulVec, dotProduct, Matrix.map_apply, T, Matrix.of_apply, if_neg h, map_add,
    map_sum, apply_ite f, map_zero, map_one, add_mul, sum_add_distrib, Finset.sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun (b : Index m D) i =>
    (if a.val + Finsupp.single i (D + 1) = b.val then (1 : S) else 0) * power x b.val)]
  simp only [hs]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, mul_add, mul_one,
    Finset.mul_sum]

private theorem kernel (D : ℕ) (H : MvPolynomial (Fin m) R) (hdeg : H.totalDegree ≤ D)
    (f : R →+* S) (δ : S) (x : Fin m → S)
    (h0 : eval₂ f x H = δ * (1 + ∑ i, x i ^ (D + 1)))
    (hp : ∀ i, eval₂ f x (pderiv i H) = δ * ((D + 1 : ℕ) : S) * x i ^ D) :
    ((L D H).map f - δ • (T D R).map f) *ᵥ (fun b => power x b.val) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
  funext a
  rw [eval_L D H hdeg, Pi.smul_apply, smul_eq_mul, row]
  split
  · next h =>
    let i := h.choose
    let s := a.val - Finsupp.single i D
    have hsa : s + Finsupp.single i D = a.val :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h.choose_spec)
    have he : power x a.val = power x s * x i ^ D := hsa ▸ power_add x s i D
    rw [eval_T_outside D f x a h, eval₂_mul, eval₂_monomial, map_one, one_mul,
      Finsupp.prod_pow, hp, he]
    change power x s * (δ * ((D + 1 : ℕ) : S) * x i ^ D) =
      δ * (((D + 1 : ℕ) : S) * (power x s * x i ^ D))
    ring
  · next h =>
    rw [eval_T_inside D f x a h, eval₂_mul, eval₂_monomial, map_one, one_mul,
      Finsupp.prod_pow, h0]
    exact mul_left_comm _ _ _

/-- A common solution makes the determinant vanish after the parameter
and the deformation variable have been specialized. -/
theorem P_vanish (D : ℕ) (H : MvPolynomial (Fin m) R) (hdeg : H.totalDegree ≤ D)
    (f : R →+* S) (δ : S) (x : Fin m → S)
    (h0 : eval₂ f x H = δ * (1 + ∑ i, x i ^ (D + 1)))
    (hp : ∀ i, eval₂ f x (pderiv i H) = δ * ((D + 1 : ℕ) : S) * x i ^ D) :
    Polynomial.eval₂ f δ (P D H) = 0 := by
  let g := Polynomial.eval₂RingHom f δ
  let A := (L D H).map Polynomial.C -
    (Polynomial.X : Polynomial R) • (T (m := m) D R).map Polynomial.C
  have hgC (r : R) : g (Polynomial.C r) = f r := Polynomial.eval₂_C f δ
  have hgX : g Polynomial.X = δ := Polynomial.eval₂_X f δ
  have he : g.mapMatrix A = (L D H).map f - δ • (T D R).map f := by
    ext i j
    simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_mul, hgC, hgX]
  change g A.det = 0
  rw [RingHom.map_det, he]
  let a : Index m D := ⟨0, by simp⟩
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (kernel D H hdeg f δ x h0 hp) (i := a)
  simp [power, a]

end SmoothedSDP.Macaulay
