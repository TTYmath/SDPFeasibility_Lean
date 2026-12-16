import SmoothedSDP.EllipsoidExact

/-!
# Entrywise rounding in an ellipsoid step

All errors are measured against the old quadratic form. The scale L
is a lower bound for that form on the Euclidean unit sphere.
-/

namespace SmoothedSDP.Ellipsoid
open Matrix Finset

variable {K : Type} [Fintype K] {A B : Matrix K K ℝ}
  {c d v : K → ℝ} {η δ L : ℝ}

private theorem l1_sq (x : K → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ (Fintype.card K : ℝ) * (x ⬝ᵥ x) := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, sq_abs,
    dotProduct, ← sq] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1 : ℝ)) (fun i => |x i|)

private theorem matrix_error {E : Matrix K K ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i j, |E i j| ≤ δ) (x : K → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (Fintype.card K : ℝ) * δ * (x ⬝ᵥ x) := by
  rw [dot_mulVec_eq_sum_sum]
  calc
    _ ≤ ∑ j, ∑ i, |x i| * δ * |x j| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _))
        (abs_nonneg _)
    _ = (∑ i, |x i|) ^ 2 * δ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (l1_sq x) hδ
      linarith only [h]

private theorem rank_one (w x : K → ℝ) :
    x ⬝ᵥ (vecMulVec w w *ᵥ x) = (x ⬝ᵥ w) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm w x, sq]

theorem shape_error (hδ : 0 ≤ δ)
    (hlo : ∀ x, L * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hsmall : (Fintype.card K : ℝ) * δ ≤ η ^ 2 * L / 8)
    (hb : ∀ i j, |B i j - ((1 + 5 * η ^ 2) * A i j -
        η * (A *ᵥ v) i * (A *ᵥ v) j)| ≤ δ) (x : K → ℝ) :
    |x ⬝ᵥ (B *ᵥ x) - ((1 + 5 * η ^ 2) * (x ⬝ᵥ (A *ᵥ x)) -
      η * (x ⬝ᵥ (A *ᵥ v)) ^ 2)| ≤ η ^ 2 * (x ⬝ᵥ (A *ᵥ x)) / 8 := by
  let w := A *ᵥ v
  let E := B - ((1 + 5 * η ^ 2) • A - η • vecMulVec w w)
  have he (i j) : |E i j| ≤ δ := by
    simp only [E, w, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      ← mul_assoc]
    exact hb i j
  have h := matrix_error hδ he x
  simp only [E, w, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, rank_one] at h
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hsmall hxx,
    mul_le_mul_of_nonneg_left (hlo x) (sq_nonneg η)])

theorem center_error [Nonempty K] (hδ : 0 ≤ δ) (hL : 0 < L) (hL' : L ≤ 1)
    (hlo : ∀ x, L * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hsmall : (Fintype.card K : ℝ) * δ ≤ η ^ 2 * L / 8)
    (hd : ∀ i, |d i - (c i - η * (A *ᵥ v) i)| ≤ δ) (x : K → ℝ) :
    (x ⬝ᵥ (d - (c - η • (A *ᵥ v)))) ^ 2 ≤ η ^ 4 * (x ⬝ᵥ (A *ᵥ x)) / 64 := by
  let e := d - (c - η • (A *ᵥ v))
  have he : ∑ i, (e i)^2 ≤ ((Fintype.card K : ℝ) * δ)^2 := by
    have hn : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    refine le_trans (sum_le_sum (g := fun _ : K => δ ^ 2) (fun i _ => ?_)) ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd i) _
    rw [sum_const, nsmul_eq_mul, card_univ, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn]) (sq_nonneg _)
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have hx : (x ⬝ᵥ e) ^ 2 ≤ (x ⬝ᵥ x) * ∑ i, (e i) ^ 2 := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x e
  have hr := he.trans (pow_le_pow_left₀ (by positivity) hsmall 2)
  have hl : L ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [hL, hL'] : L ^ 2 ≤ L) hxx).trans (hlo x)
  refine hx.trans ((mul_le_mul_of_nonneg_left hr hxx).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ η ^ 4)]

end SmoothedSDP.Ellipsoid
