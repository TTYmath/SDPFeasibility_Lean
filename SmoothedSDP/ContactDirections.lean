import SmoothedSDP.Witness
import SmoothedSDP.Split

/-!
# The two directions used in profile selection

Encode a symmetric matrix by the coefficients of the independent entries
in the trace pairing. The diagonal coefficients are unchanged, and the
off-diagonal coefficients are doubled.
-/

noncomputable section
namespace SmoothedSDP.Contact

open Matrix Finset

/-- Number of independent coefficients in the vector and matrix cases. -/
def widths (n m : ℕ) : Bool → ℕ
  | false => m
  | true => Fintype.card (Sym2 (Fin n))

variable {n m : ℕ}

theorem widths_le (hmn : m ≤ n ^ 2) : ∀ k, widths n m k ≤ n ^ 2 := by
  rintro (_ | _)
  · exact hmn
  · simp only [widths, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_le_of_le_mul (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n])

/-- Squared form of (12), using the trace of the matrix whose entries
are themselves the coefficients. -/
theorem traceCoeff_sq {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    (∑ i, ∑ j, Y i j ^ 2) ≤ ∑ c, (Grid.traceCoeff Y c) ^ 2 ∧
      (∑ c, (Grid.traceCoeff Y c) ^ 2) ≤ 2 * (∑ i, ∑ j, Y i j ^ 2) := by
  have heq : (∑ c, (Grid.traceCoeff Y c) ^ 2) =
      ∑ i, ∑ j, Grid.traceCoeff Y s(i,j) * Y j i := by
    simp only [sq]
    change Grid.traceCoeff Y ⬝ᵥ Grid.traceCoeff Y = _
    rw [← Grid.trace_fromEntries]
    rfl
  rw [heq]
  constructor
  · refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    rw [Grid.traceCoeff_apply hY, hY.apply i j]
    split <;> nlinarith [sq_nonneg (Y i j)]
  · simp only [Finset.mul_sum]
    refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    rw [Grid.traceCoeff_apply hY, hY.apply i j]
    split <;> nlinarith [sq_nonneg (Y i j)]

/-- The Euclidean coefficient norm lies between the Frobenius norm and
sqrt(2) times the Frobenius norm. -/
theorem traceCoeff_norm {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    Real.sqrt (∑ i, ∑ j, Y i j ^ 2) ≤ Real.sqrt (∑ c, (Grid.traceCoeff Y c) ^ 2) ∧
      Real.sqrt (∑ c, (Grid.traceCoeff Y c) ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∑ i, ∑ j, Y i j ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨Real.sqrt_le_sqrt (traceCoeff_sq hY).1, Real.sqrt_le_sqrt (traceCoeff_sq hY).2⟩

variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
  {b : Fin m → ℝ} {s r : ℝ}

/-- Both coefficient vectors of a normalized contact. -/
def directions (w : Witness A B b s r) : ∀ k : Bool, Fin (widths n m k) → ℝ
  | false => w.x
  | true => fun i => Grid.traceCoeff w.Y ((Fintype.equivFin _).symm i)

/-- Reindexing the matrix coefficients does not affect their squared norm. -/
theorem directions_true_sq (w : Witness A B b s r) :
    (∑ i, (directions w true i) ^ 2) = ∑ c, (Grid.traceCoeff w.Y c) ^ 2 :=
  (Fintype.equivFin (Sym2 (Fin n))).symm.sum_comp (fun c => Grid.traceCoeff w.Y c ^ 2)

/-- Both coefficient vectors satisfy the lower norm hypothesis of Lemma 9. -/
theorem directions_norm (w : Witness A B b s r) : ∀ k, 1 ≤ ∑ i, (directions w k i) ^ 2 := by
  rintro (_ | _)
  · change 1 ≤ ∑ i, w.x i ^ 2
    apply Real.one_le_sqrt.mp
    rw [← w.norm_x]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (fun j _ => sq_nonneg (w.x j)) (mem_univ i))
  · rw [directions_true_sq]
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (fun j => w.Y j j)
    have hd : w.Y j j = 1 := hj.symm.trans w.diag
    refine le_trans ?_ (single_le_sum (fun c _ => sq_nonneg (Grid.traceCoeff w.Y c))
      (mem_univ s(j,j)))
    rw [Grid.traceCoeff_apply (isHermitian_iff_isSymm.mp w.psd_Y.isHermitian),
      if_pos rfl, hd, one_pow]

/-- The maximum diagonal controls every entry of a PSD matrix. -/
theorem Witness.entry_bound (w : Witness A B b s r) (i j : Fin n) : |w.Y i j| ≤ 1 := by
  have hd (k) : w.Y k k ≤ 1 :=
    (le_sup' (fun l => w.Y l l) (mem_univ k)).trans_eq w.diag
  have h₁ := w.psd_Y.dotProduct_mulVec_nonneg
    (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h₂ := w.psd_Y.dotProduct_mulVec_nonneg
    (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hY := isHermitian_iff_isSymm.mp w.psd_Y.isHermitian
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    single_dotProduct, mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply,
    one_mul, hY.apply i j] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [hd i, hd j], by linarith [hd i, hd j]⟩

theorem directions_entry (w : Witness A B b s r) :
    ∀ k i, |directions w k i| ≤ 2 := by
  rintro (_ | _) i
  · change |w.x i| ≤ 2
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.x (show Fin m from i)).trans (by rw [w.norm_x]; norm_num)
  · have h (c : Sym2 (Fin n)) : |Grid.traceCoeff w.Y c| ≤ 2 := by
      induction c using Sym2.ind with
      | _ a b =>
        rw [Grid.traceCoeff_apply (isHermitian_iff_isSymm.mp w.psd_Y.isHermitian)]
        split
        · exact (w.entry_bound a b).trans (by norm_num)
        · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_of_le_one_right (by norm_num) (w.entry_bound a b)
    exact h ((Fintype.equivFin _).symm i)

/-- The upper coefficient norm estimate in Section 3. -/
theorem directions_upper (w : Witness A B b s r) (hmn : m ≤ n ^ 2) :
    ∀ k, (∑ i, (directions w k i) ^ 2) ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
  intro k
  have hn : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (n ^ 2)
  calc
    _ ≤ ∑ _ : Fin (widths n m k), (2 : ℝ) ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (directions_entry w k i) _
    _ = (widths n m k : ℝ) * 2 ^ 2 := by simp
    _ ≤ ((n : ℝ) ^ 2) ^ 2 * 2 ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by exact_mod_cast widths_le hmn k) hn) (by positivity)
    _ = _ := by rw [mul_pow, mul_comm]

end SmoothedSDP.Contact
