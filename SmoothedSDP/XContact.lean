import SmoothedSDP.MatrixComplement
import SmoothedSDP.YProduct
import SmoothedSDP.FreshColumn

/-!
# Contacts for a fixed rational subspace of vector coefficients

The selected label determines the dimension and height. Conditioning on a
subspace of those invariants permits the kernel basis to be fixed before
the draws, even if the original choice attaining the profile was different.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Finset Sign Scales

variable {n m N ℓ e s u i : ℕ} {ξ : ℝ}

/-- Radius for testing a retained entry of the first draw. -/
def xFirstRadius (N s m i : ℕ) :=
  (precisionBase N ^ (stageNat s (depth m) i - 20))⁻¹

/-- Radius for a constraint row of the reverse test. -/
def xSecondRadius (N s m i : ℕ) :=
  (precisionBase N ^ (s - stageNat s (depth m) i - 20))⁻¹

/-- The shifted projected pencil in equation (29), using V including
the fixed input matrices. -/
def xStar (N s : ℕ) (V : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin m → ℝ) (t : ℝ) :=
  pencil V x₀ + t • A₀ + (precisionBase N ^ (s - 2))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem xInput_le (N : ℕ) : inputBudget N ≤ contactScale N := by
  have h := inputBudget_ge N
  exact ((le_self_pow₀ (one_le_two.trans h) (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4))).trans
      (inputBudget_scale N)

theorem xScale_ge (N : ℕ) : 2 ≤ contactScale N := (inputBudget_ge N).trans (xInput_le N)

theorem xData_le (N : ℕ) : (2 : ℝ) ^ (N + 1) ≤ contactScale N := by
  refine le_trans ?_ (xInput_le N)
  exact pow_le_pow_right₀ (by norm_num)
    ((show N + 1 ≤ N + 2 by omega).trans (Nat.le_self_pow (by decide) _))

theorem xDim_le (h : n ≤ N) : (n : ℝ) ≤ contactScale N :=
  (inputBudget_dim h).trans (xInput_le N)

theorem xRoom (N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    16 * contactScale N ^ k ≤ precisionBase N := by
  have hc := xScale_ge N
  rw [← contactScale_pow]
  calc
    _ ≤ contactScale N ^ 4 * contactScale N ^ k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two hc _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_two.trans hc) (by omega)

theorem xBase_ge (N : ℕ) : 16 ≤ precisionBase N := by simpa using xRoom N (Nat.zero_le 8)

theorem xPow_shift (N : ℕ) {k : ℕ} (hk : k ≤ s) :
    precisionBase N ^ k * (precisionBase N ^ s)⁻¹ = (precisionBase N ^ (s - k))⁻¹ := by
  have hr := zero_lt_one.trans (precisionBase_gt_one N)
  conv_lhs =>
    rw [← Nat.sub_add_cancel hk, pow_add, _root_.mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]

theorem xRadius_mono (N : ℕ) (h : i ≤ s) :
    (precisionBase N ^ s)⁻¹ ≤ (precisionBase N ^ i)⁻¹ :=
  inv_anti₀ (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)
    (pow_le_pow_right₀ (precisionBase_gt_one N).le h)

theorem xContact_error (N : ℕ) (hs : s ≤ n ^ 160) :
    (contactRadius n N ^ 20)⁻¹ ≤ (precisionBase N ^ s)⁻¹ := by
  rw [contactRadius, ← pow_mul]
  exact xRadius_mono _ (by omega)

/-- The squared distance condition gives a coordinate estimate with no
loss from the dimension. -/
theorem projection_entry_le {Q : Matrix (Fin e) (Fin m) ℤ}
    {x x₀ : Fin m → ℝ} (hp : CoefficientProjection Q x x₀ ((precisionBase N ^ s)⁻¹))
    (j : Fin m) : |x j - x₀ j| ≤ (precisionBase N ^ s)⁻¹ := by
  have hr := zero_lt_one.trans (precisionBase_gt_one N)
  exact abs_le_of_sq_le_sq ((single_le_sum (fun l _ => sq_nonneg (x l - x₀ l))
    (mem_univ j)).trans hp.error) (by positivity)

variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {w : Contacts hA h₀ b dual N ℓ}
variable {U : ↥(badGrid hA h₀ b dual N ℓ)} {Q : Matrix (Fin e) (Fin m) ℤ}

def xContact (w : Contacts hA h₀ b dual N ℓ) (Q : Matrix (Fin e) (Fin m) ℤ)
    (ξ : ℝ) (s u : ℕ) (U : ↥(badGrid hA h₀ b dual N ℓ)) : Prop :=
  selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (false, s, e, u) ∧
    coefficientDist (w U).x (realRowSpace Q) ≤ (precisionBase N ^ s)⁻¹

theorem xContact.parameters (h : xContact w Q ξ s u U) (hξ : ξ ≤ 1 / 1000) :
    let β := beta ((2 : ℝ) ^ ℓ) (false, s, e, u)
    n ^ 100 ≤ s ∧ s ≤ n ^ 160 ∧ 1 ≤ e ∧ 30 * e ≤ m ∧
      3 / 100 * (e : ℝ) ≤ β ∧ β < ξ * m ∧ 0 ≤ β ∧ β ≤ m := by
  intro β
  obtain ⟨_,hs,hs',he,hlo,hh,_⟩ := h.1
  change 3 / 100 * (e : ℝ) ≤ β at hlo
  change β < ξ * m at hh
  have hmul := mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg (α := ℝ) m)
  refine ⟨hs,hs',he,?_,hlo,hh,le_trans (by positivity) hlo,?_⟩
  · exact_mod_cast (by linarith only [hlo,hh,hmul] : (30 : ℝ) * e ≤ m)
  · linarith only [hh,hmul,Nat.cast_nonneg (α := ℝ) m]

theorem xContact.admissible (h : xContact w Q ξ s u U) (hQ : Function.Surjective Q.mulVec) :
    Admissible Q (w U).x ((precisionBase N ^ s)⁻¹) :=
  (admissible_iff_coefficientDist
    (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le _))).mpr
      ⟨hQ,h.2⟩

theorem xContact.kernel (h : xContact w Q ξ s u U) (hQ : Function.Surjective Q.mulVec)
    (hd : height Q = Real.sqrt u) (hn : 2 ≤ n) (hmn : m ≤ n ^ 2)
    (hw : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ) :
    ∃ B, KernelBasis ((2 : ℝ) ^ ℓ) Q B := by
  refine kernel_basis_of_minimizer hn hmn hw (h.admissible hQ) ?_
  rw [hd]
  exact h.1.2.2.2.2.2.2.1

theorem xContact.projection (h : xContact w Q ξ s u U) (hQ : Function.Surjective Q.mulVec) :
    ∃ x₀, CoefficientProjection Q (w U).x x₀ ((precisionBase N ^ s)⁻¹) ∧ ‖x₀‖ ≤ 2 := by
  obtain ⟨x₀,hp⟩ := (h.admissible hQ).projection
  refine ⟨x₀,hp,(pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun j => ?_⟩
  have h₁ := (norm_le_pi_norm (w U).x j).trans_eq (w U).norm_x
  have h₂ := (projection_entry_le hp j).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ (precisionBase_gt_one N).le))
  rw [Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at h₁
  rw [abs_sub_comm] at h₂
  exact (abs_le.mp h₂).elim fun _ _ => abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁])

end SmoothedSDP.Lattice
