import SmoothedSDP.FromContacts

/-!
# From a normalized contact to the first Y test

The coefficient vector uses doubled off-diagonal entries of Y, whereas
a row of the input consists of ordinary upper-triangular entries.
Transport the contact residual to a nearby coefficient vector, allowing
two units of precision for the number and size of the entries.
-/

noncomputable section
namespace SmoothedSDP

open Matrix Finset

namespace Grid

variable {n H : ℕ}

/-- The ordinary upper triangle in the same unordered-pair indexing
as the independent random entries. -/
def entries (M : Matrix (Fin n) (Fin n) ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => M (min i j) (max i j), fun i j => by
    dsimp
    rw [min_comm i j, max_comm i j]⟩

theorem entries_apply {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (i j : Fin n) :
    entries M s(i,j) = M i j := by
  change M (min i j) (max i j) = M i j
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, hM.apply i j]

theorem fromEntries_entries {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    fromEntries (entries M) = M := by
  ext i j
  exact entries_apply hM i j

@[simp] theorem entries_fromEntries (u : Sym2 (Fin n) → ℝ) :
    entries (fromEntries u) = u := by
  ext c
  induction c using Sym2.ind with
  | _ i j => exact entries_apply (fromEntries_symm u) i j

theorem entries_add (M P : Matrix (Fin n) (Fin n) ℝ) :
    entries (M + P) = entries M + entries P := by
  ext c
  induction c using Sym2.ind with
  | _ i j => rfl

@[simp] theorem entries_noise (z : Sym2 (Fin n) → Fin H) :
    entries (noise z) = fun k => ((z k).val : ℝ) := by
  rw [noise_eq_fromEntries, entries_fromEntries]

theorem entries_le (M : Matrix (Fin n) (Fin n) ℝ) {C : ℝ}
    (hM : ∀ i j, |M i j| ≤ C) (k : Sym2 (Fin n)) : |entries M k| ≤ C := by
  induction k using Sym2.ind with
  | _ i j => exact hM (min i j) (max i j)

end Grid

namespace Contact

open Lattice Sign

variable {n m N A : ℕ}

private theorem row_size (hnN : n ≤ N) :
    (widths n m true : ℝ) * (2 : ℝ) ^ (N + 1) ≤ precisionBase N := by
  have hw : widths n m true ≤ n ^ 2 := widths_le (n := n) (m := 0) (Nat.zero_le _) true
  have hd : (widths n m true : ℝ) ≤ (2 : ℝ) ^ ((N + 2) ^ 2) := by
    have hp : widths n m true ≤ (N + 2) ^ 2 := hw.trans (Nat.pow_le_pow_left (by omega) 2)
    exact_mod_cast hp.trans Nat.lt_two_pow_self.le
  have he : (N + 2) ^ 2 + (N + 1) ≤ (N + 2) ^ 100 := by
    have h : N + 1 ≤ (N + 2) ^ 2 :=
      (by omega : N + 1 ≤ N + 2).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    calc
      _ ≤ (N + 2) ^ 2 * 2 := by omega
      _ ≤ (N + 2) ^ 2 * (N + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (N + 2) ^ 3 := by rw [pow_succ _ 2]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have h := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 ^ (N + 1))
  rw [← pow_add] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num) he)

/-- Scalar estimate for replacing the coefficient vector in a row test. -/
private theorem move_row {p T : ℕ} {R C z : ℝ} (q y v : Fin p → ℝ)
    (hR : 2 ≤ R) (hC : 0 ≤ C) (hsize : (p : ℝ) * C ≤ R)
    (hq : ∀ k, |q k| ≤ C) (hA : 2 ≤ A) (hT : A ≤ T)
    (hclose : (∑ k, (y k - v k) ^ 2) ≤ ((R ^ A)⁻¹) ^ 2)
    (herr : |(∑ k, q k * y k) - z| ≤ ((R ^ T) ^ 20)⁻¹) :
    |(∑ k, q k * v k) - z| ≤ (R ^ (A - 2))⁻¹ := by
  have hR₁ : 1 ≤ R := one_le_two.trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hδ : 0 < (R ^ A)⁻¹ := inv_pos.mpr (pow_pos hR₀ _)
  have herr' : ((R ^ T) ^ 20)⁻¹ ≤ (R ^ A)⁻¹ := by
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos hR₀ _) (pow_le_pow_right₀ hR₁ (by omega))
  have hd : |(∑ k, q k * v k) - ∑ k, q k * y k| ≤ R * (R ^ A)⁻¹ := by
    rw [abs_sub_comm, ← sum_sub_distrib]
    calc
      _ ≤ ∑ k, |q k * y k - q k * v k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin p, C * (R ^ A)⁻¹ := by
        apply sum_le_sum
        intro k _
        rw [← mul_sub, abs_mul]
        have hk : |y k - v k| ≤ (R ^ A)⁻¹ :=
          abs_le_of_sq_le_sq ((single_le_sum (f := fun i => (y i - v i) ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ k)).trans hclose) hδ.le
        exact mul_le_mul (hq k) hk (abs_nonneg _) hC
      _ = (p : ℝ) * C * (R ^ A)⁻¹ := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize hδ.le
  calc
    _ ≤ |(∑ k, q k * v k) - ∑ k, q k * y k| + |(∑ k, q k * y k) - z| :=
        abs_sub_le _ _ _
    _ ≤ R * (R ^ A)⁻¹ + (R ^ A)⁻¹ := add_le_add hd (herr.trans herr')
    _ = (R + 1) * (R ^ A)⁻¹ := by ring
    _ ≤ R ^ 2 * (R ^ A)⁻¹ := mul_le_mul_of_nonneg_right (by nlinarith only [hR]) hδ.le
    _ = _ := by
      conv_lhs => rw [show A = A - 2 + 2 by omega, pow_add, _root_.mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hR₀ 2).ne', one_mul]

variable [NeZero n]
variable {actual : Fin m → Matrix (Fin n) (Fin n) ℝ}
  {B : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ} {s r : ℝ}

/-- Pair the independent matrix entries with the coefficient direction. -/
theorem directions_true_pairing (w : Witness actual B b s r)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (∑ k, Grid.entries M ((Fintype.equivFin _).symm k) * directions w true k) =
      (M * w.Y).trace := by
  have h := (Fintype.equivFin (Sym2 (Fin n))).symm.sum_comp
    (fun c => Grid.entries M c * Grid.traceCoeff w.Y c)
  refine h.trans ?_
  exact (Grid.trace_fromEntries (Grid.entries M) w.Y).symm.trans
    (by rw [Grid.fromEntries_entries (isHermitian_iff_isSymm.mp hM)])

/-- Any single trace constraint is bounded by the combined contact error. -/
theorem Witness.constraint_residual (w : Witness actual B b s r) (j : Fin m) :
    |(actual j * w.Y).trace - w.u * b j| ≤ (r ^ 20)⁻¹ := by
  let y := constraints actual w.Y - w.u • b
  have h : |y j| ≤ Real.sqrt (∑ i, (y i) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (y i) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
  exact h.trans ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans w.err))

/-- Residual of the projected direction in each actual input row. -/
theorem Witness.y_residual (w : Witness actual B b s (contactRadius n N))
    (hsym : ∀ j, (actual j).IsHermitian) (hbound : ∀ j i k, |actual j i k| ≤ (2 : ℝ) ^ (N + 1))
    (hn : 2 ≤ n) (hnN : n ≤ N) (hA : 23 ≤ A) (hA' : A ≤ n ^ 160)
    (v₀ : Fin (widths n m true) → ℝ)
    (hclose : (∑ k, (directions w true k - v₀ k) ^ 2) ≤ ((precisionBase N ^ A)⁻¹) ^ 2) :
    ∀ j, |(∑ k, Grid.entries (actual j) ((Fintype.equivFin _).symm k) * v₀ k) - w.u * b j| ≤
      (precisionBase N ^ (A - 2))⁻¹ := by
  have hR : 2 ≤ precisionBase N := by
    have hi : 1 ≤ (N + 2) ^ 100 :=
      ((Nat.le_trans (by decide : 1 ≤ 2) (hn.trans hnN)).trans (Nat.le_add_right N 2)).trans
        (Nat.le_self_pow (by decide : 100 ≠ 0) _)
    exact (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hi)
  intro j
  refine move_row _ (directions w true) v₀ hR (by positivity) (row_size hnN)
    (fun k => Grid.entries_le _ (hbound j) _) (by omega) hA' hclose ?_
  exact (congrArg (fun t : ℝ => |t - w.u * b j|) (directions_true_pairing w (hsym j))).trans_le
    (w.constraint_residual j)

end Contact
end SmoothedSDP
