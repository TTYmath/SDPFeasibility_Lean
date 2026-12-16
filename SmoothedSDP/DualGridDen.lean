import SmoothedSDP.DualGrid
import SmoothedSDP.DualSampleClear

/-!
# Common denominators for the interpolation weights

Each nonzero difference of two grid nodes divides n factorial. Clearing
one such factor for every term of the tensor product gives an explicit
integer interpolation formula. The common denominator has polynomial
binary length, including the factor that clears the determinant samples.
-/

noncomputable section
namespace SmoothedSDP.DualGrid
open MvPolynomial Finset Matrix

variable {n m ℓ N : ℕ} {σ : Type}

/-- A common denominator for every scalar weight of the tensor formula. -/
def weightDen (n m : ℕ) := n.factorial ^ (n * (m + 1))

theorem weightDen_pos (n m : ℕ) : 0 < weightDen n m := Nat.pow_pos (Nat.factorial_pos _)

theorem weightDen_le (n m : ℕ) : weightDen n m ≤ 2 ^ (n ^ 3 * (m + 1)) := by
  have h : n.factorial ≤ (2 ^ n) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  exact (Nat.pow_le_pow_left h (n * (m + 1))).trans_eq (by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring)

theorem weightDen_size (n m : ℕ) : (weightDen n m).size ≤ n ^ 3 * (m + 1) + 1 :=
  Nat.size_le.mpr ((weightDen_le n m).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

private theorem quotient_cast (u v : Fin (n + 1)) (hne : v ≠ u) :
    (((n.factorial : ℤ) / (u.val - v.val : ℤ) : ℤ) : ℚ) =
      (n.factorial : ℚ) * ((u.val : ℚ) - v.val)⁻¹ := by
  have hd : (u.val - v.val : ℤ) ∣ (n.factorial : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)
  have hne' : (u.val : ℚ) - v.val ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (Fin.ext (Nat.cast_injective h.symm)))
  rw [← div_eq_mul_inv, eq_div_iff hne']
  exact_mod_cast Int.ediv_mul_cancel hd

def factorInt (i : σ) (u : Fin (n + 1)) : MvPolynomial σ ℤ :=
  ∏ v ∈ univ.erase u, C ((n.factorial : ℤ) / (u.val - v.val : ℤ)) * (X i - C (v.val : ℤ))

theorem factorInt_cast (i : σ) (u : Fin (n + 1)) :
    MvPolynomial.map (Int.castRingHom ℚ) (factorInt i u) =
      C ((n.factorial : ℚ) ^ n) * factor i u := by
  rw [factorInt, map_prod]
  calc
    _ = ∏ v ∈ univ.erase u, C (n.factorial : ℚ) *
        (C (((u.val : ℚ) - v.val)⁻¹) * (X i - C (v.val : ℚ))) := by
      refine prod_congr rfl fun v hv => ?_
      rw [map_mul, map_sub, map_C, map_C, map_X]
      change C (((n.factorial : ℤ) / (u.val - v.val : ℤ) : ℤ) : ℚ) *
        (X i - C (((v.val : ℤ)) : ℚ)) = _
      rw [quotient_cast u v (mem_erase.mp hv).1, Int.cast_natCast, map_mul, mul_assoc]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, map_pow, factor]

theorem weight_cast (y : Fin (m + 1) → Fin (n + 1)) :
    MvPolynomial.map (Int.castRingHom ℚ) (∏ i, factorInt i (y i)) =
      C (weightDen n m : ℚ) * ∏ i, factor i (y i) := by
  simp only [map_prod, factorInt_cast, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, weightDen, Nat.cast_pow, pow_mul, map_pow]

/-- Numerator for any rational table given over one common denominator. -/
def coefficientInt (f : (Fin (m + 1) → Fin (n + 1)) → ℤ) (j : Fin n) :
    MvPolynomial (Fin m) ℤ :=
  (finSuccEquiv ℤ m (∑ y, C (f y) * ∏ i, factorInt i (y i))).coeff j.val

theorem coefficientInt_cast {D : ℕ} {f : Table n m}
    {g : (Fin (m + 1) → Fin (n + 1)) → ℤ} (hf : ∀ y, (g y : ℚ) = (D : ℚ) * f y)
    (j : Fin n) (a : Fin m →₀ ℕ) :
    ((coeff a (coefficientInt g j) : ℤ) : ℚ) =
      ((D * weightDen n m : ℕ) : ℚ) * coeff a (coefficient f j) := by
  rw [coefficientInt, finSuccEquiv_coeff_coeff, coeff_sum, Int.cast_sum, coefficient_formula,
    Nat.cast_mul, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he := congrArg (coeff (Finsupp.cons j.val a)) (weight_cast y)
  rw [coeff_map, coeff_C_mul] at he
  rw [coeff_C_mul, Int.cast_mul, hf]
  change _ * (Int.castRingHom ℚ) (coeff _ _) = _
  rw [he]
  ring

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (A : Fin m → Matrix (Fin n) (Fin n) ℚ)

def commonDen := dualDen A₀ A ^ n * weightDen n m

theorem commonDen_pos : 0 < commonDen A₀ A :=
  Nat.mul_pos (Nat.pow_pos (dualDen_pos _ _)) (weightDen_pos _ _)

theorem commonDen_size (b : Fin m → ℚ) (hsize : gridSize A₀ b A ℓ ≤ N) :
    (commonDen A₀ A).size ≤ N * n + n ^ 3 * (m + 1) + 1 := by
  apply Nat.size_le.mpr
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (dualDen_le A₀ b A hsize) n)
    (weightDen_le n m)
  rw [← pow_mul, ← pow_add] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- An explicit integer polynomial for each inequality of the perturbed pencil. -/
def recoveredInt (U : Perturbation n m ℓ) :=
  coefficientInt (fun y : Fin (m + 1) → Fin (n + 1) =>
    (dualSampleInt A₀ A U (fun i => y i.succ) (y 0)).det)

theorem recoveredInt_cast (U : Perturbation n m ℓ) (j : Fin n) (a : Fin m →₀ ℕ) :
    ((coeff a (recoveredInt A₀ A U j) : ℤ) : ℚ) =
      (commonDen A₀ A : ℚ) * coeff a (coefficient (samples A₀ (perturbedRat A U)) j) :=
  coefficientInt_cast (D := dualDen A₀ A ^ n) (fun _ => dualSampleInt_det A₀ A U _ _) j a

theorem coefficient_den_dvd (U : Perturbation n m ℓ) (j : Fin n) (a : Fin m →₀ ℕ) :
    (coeff a (coefficient (samples A₀ (perturbedRat A U)) j)).den ∣ commonDen A₀ A := by
  have he := recoveredInt_cast A₀ A U j a
  let Z := coeff a (recoveredInt A₀ A U j)
  let D := commonDen A₀ A
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (commonDen_pos A₀ A).ne'
  have hq : Rat.divInt Z D = coeff a (coefficient (samples A₀ (perturbedRat A U)) j) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff hD, mul_comm _ (D : ℚ)]
    exact he
  rw [← hq]
  exact_mod_cast Rat.den_dvd Z D

theorem recoveredInt_map (U : Perturbation n m ℓ) (j : Fin n) :
    MvPolynomial.map (Int.castRingHom ℚ) (recoveredInt A₀ A U j) =
      C (commonDen A₀ A : ℚ) * coefficient (samples A₀ (perturbedRat A U)) j := by
  ext a
  rw [coeff_map, coeff_C_mul]
  exact recoveredInt_cast A₀ A U j a

theorem recoveredInt_degree (U : Perturbation n m ℓ) (j : Fin n) :
    (recoveredInt A₀ A U j).totalDegree ≤ n - j.val := by
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hh : (MvPolynomial.map (Int.castRingHom ℚ) (recoveredInt A₀ A U j)).totalDegree ≤
      n - j.val := by
    rw [recoveredInt_map]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact coefficient_degree _ _ _
  rwa [totalDegree, support_map_of_injective _ hi] at hh

theorem eval_recoveredInt (U : Perturbation n m ℓ) (j : Fin n) (x : Fin m → ℝ) :
    eval x (MvPolynomial.map (Int.castRingHom ℝ) (recoveredInt A₀ A U j)) =
      (commonDen A₀ A : ℝ) * eval x (realCoeff (samples A₀ (perturbedRat A U)) j) := by
  have h : MvPolynomial.map (Int.castRingHom ℝ) (recoveredInt A₀ A U j) =
      C (commonDen A₀ A : ℝ) * realCoeff (samples A₀ (perturbedRat A U)) j := by
    ext a
    rw [coeff_map, coeff_C_mul, realCoeff, coeff_map]
    have he := congrArg (Rat.cast : ℚ → ℝ) (recoveredInt_cast A₀ A U j a)
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at he
    exact he
  rw [h, map_mul, eval_C]

/-- The n recovered integer polynomials decide dual feasibility for every
realization of the upper-triangular random input. -/
theorem dual_iff_integer (U : Perturbation n m ℓ)
    (hA : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    Sign.Dual (perturbed (fun i => (A i).map (Rat.cast : ℚ → ℝ)) U) (A₀.map (Rat.cast : ℚ → ℝ)) ↔
    ∃ x : Fin m → ℝ, ∀ j : Fin n,
      0 ≤ eval x (MvPolynomial.map (Int.castRingHom ℝ) (recoveredInt A₀ A U j)) := by
  have hh : ∀ i, ((perturbedRat A U i).map (Rat.cast : ℚ → ℝ)).IsHermitian := by
    intro i
    exact ((congrFun (cast_perturbedRat A U) i).symm ▸ symmetric hA U i)
  have he := dual_iff A₀ (perturbedRat A U) hh h₀
  rw [cast_perturbedRat] at he
  rw [he]
  have hpos : 0 < (commonDen A₀ A : ℝ) := by exact_mod_cast commonDen_pos A₀ A
  simp only [eval_recoveredInt, mul_nonneg_iff_of_pos_left hpos]

end SmoothedSDP.DualGrid
