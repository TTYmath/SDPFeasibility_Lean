import SmoothedSDP.EllipsoidPlan
import SmoothedSDP.EllipsoidRoundBounds
import Mathlib.Analysis.Matrix.PosDef

/-! Uniform real bounds used to control dyadic rounding. -/
noncomputable section
namespace SmoothedSDP.Ellipsoid
open Matrix

def lower (t : ℕ) := ((2:ℝ)^t)⁻¹
def upper (b t : ℕ) := (2:ℝ)^(height b + t)

theorem eta_cast (n : ℕ) : (eta n : ℝ) = 1 / (1024 * (n:ℝ)) := by
  simp [eta]

theorem small {n b t : ℕ} (hn : 0 < n) (ht : t ≤ steps n b) :
    (n:ℝ) * lower (precision n b) ≤ (eta n : ℝ)^2 * lower t / 8 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn' : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hl : (2:ℝ)^t * 2^23 * (n:ℝ)^3 ≤ (2:ℝ)^precision n b := by
    rw [precision,pow_add,pow_add,mul_comm 3 n,pow_mul]
    gcongr
    norm_num
  rw [eta_cast,lower,lower]
  field_simp
  linarith only [hl]

theorem lower_pos (t : ℕ) : 0 < lower t := by unfold lower; positivity
theorem lower_le (t : ℕ) : lower t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
theorem upper_ge (b t : ℕ) : 1 ≤ upper b t := one_le_pow₀ (by norm_num)
theorem upper_succ (b t : ℕ) : upper b (t+1) = 2 * upper b t := by
  simp only [upper,← Nat.add_assoc,pow_succ']
theorem lower_succ (t : ℕ) : lower (t+1) = lower t / 2 := by
  rw [lower,lower,pow_succ',_root_.mul_inv_rev,div_eq_mul_inv]

variable {K : Type} [Fintype K] [DecidableEq K]

structure Bounds (b t : ℕ) (s : State K) : Prop where
  pd : (realMat s.A).PosDef
  lo : ∀ x, lower t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realMat s.A *ᵥ x)
  hi : ∀ x, x ⬝ᵥ (realMat s.A *ᵥ x) ≤ upper b t * (x ⬝ᵥ x)
  center : ∀ i, |embed s.z i| ≤ 2 * upper b t

def Inside (s : State K) (y : K → ℝ) :=
  ∀ x, (x ⬝ᵥ (y - embed s.z))^2 ≤ x ⬝ᵥ (realMat s.A *ᵥ x)

theorem start_matrix (K : Type) [DecidableEq K] (b : ℕ) :
    realMat (initial K b).A = upper b 0 • (1 : Matrix K K ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [realMat,initial,upper,h]

theorem start_bounds (K : Type) [Fintype K] [DecidableEq K] (b : ℕ) :
    Bounds b 0 (initial K b) := by
  have hu := upper_ge b 0
  constructor
  · rw [start_matrix]
    exact Matrix.PosDef.one.smul (by linarith : 0 < upper b 0)
  · intro x
    rw [start_matrix,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((lower_le _).trans hu)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
  · intro x
    rw [start_matrix,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  · intro i
    simp only [embed,initial,Pi.zero_apply,Rat.cast_zero,abs_zero]
    linarith

variable {A : Matrix K K ℚ} {g : K → ℚ}

omit [DecidableEq K] in
theorem normalize_bounds (hA : (realMat A).PosDef) (hg : g ≠ 0) :
    0 < scale (g ⬝ᵥ (A *ᵥ g)) ∧
    1/16 ≤ embed (normalized A g) ⬝ᵥ (realMat A *ᵥ embed (normalized A g)) ∧
    embed (normalized A g) ⬝ᵥ (realMat A *ᵥ embed (normalized A g)) ≤ 1 := by
  have hne : embed g ≠ 0 := by
    intro h
    exact hg (funext fun i => Rat.cast_injective (α := ℝ) (by
      simpa [embed] using congrFun h i))
  have hq : 0 < g ⬝ᵥ (A *ᵥ g) := by
    have hp := hA.dotProduct_mulVec_pos hne
    rw [star_trivial] at hp
    have he : ((g ⬝ᵥ (A *ᵥ g) : ℚ) : ℝ) = embed g ⬝ᵥ (realMat A *ᵥ embed g) := by
      simp [dotProduct, mulVec, realMat, embed]
    rw [← he] at hp
    exact_mod_cast hp
  refine ⟨scale_pos hq,?_⟩
  have hnorm : embed (normalized A g) ⬝ᵥ (realMat A *ᵥ embed (normalized A g)) =
      (((scale (g ⬝ᵥ (A *ᵥ g)))^2 * (g ⬝ᵥ (A *ᵥ g)) : ℚ) : ℝ) := by
    have he (v : K → ℚ) :
        embed v ⬝ᵥ (realMat A *ᵥ embed v) = ((v ⬝ᵥ (A *ᵥ v) : ℚ) : ℝ) := by
      simp [dotProduct, mulVec, realMat, embed]
    rw [he,normalized,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,pow_two,mul_assoc]
  rw [hnorm]
  constructor
  · have he : ((1/16 : ℚ) : ℝ) = 1 / 16 := by norm_num
    rw [← he]
    exact Rat.cast_le.mpr (scale_bound hq).1
  · exact_mod_cast (scale_bound hq).2

omit [DecidableEq K] in
theorem normalize_upper (hA : (realMat A).PosDef) (g : K → ℚ) :
    embed (normalized A g) ⬝ᵥ (realMat A *ᵥ embed (normalized A g)) ≤ 1 := by
  by_cases h : g = 0
  · have he : embed (normalized A g) = 0 := by ext; simp [h,embed,normalized]
    simp [he]
  exact (normalize_bounds hA h).2.2

end SmoothedSDP.Ellipsoid
