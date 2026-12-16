import SmoothedSDP.Porkolab
import SmoothedSDP.VerifiedSchedule

/-!
# A polynomial preliminary test using a constant number of constraints

A symmetric matrix B fails to be PSD exactly when some PSD matrix Y
has trace(BY) ≤ −1. This also handles singular indefinite input.
-/
namespace SmoothedSDP.PK
open Matrix Sign Finset
variable {n m h : ℕ}

def negative (A₀ : Matrix (Fin n) (Fin n) ℚ) : System n 1 := fun _ => (A₀,-1)

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)
local notation "B" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "M" => denseSize A₀ b X

theorem negative_iff (h₀ : (B).IsHermitian) :
    linearPSD (negative A₀) ↔ ¬ (B).PosSemidef := by
  constructor
  · rintro ⟨Y,hY,hy⟩ h
    have hn := hy (0,false)
    simp only [negative,Rat.cast_neg,Rat.cast_one] at hn
    linarith [trace_product_nonneg h hY]
  · intro h
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right h₀] at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    let Y := vecMulVec v (star v)
    have ht : (B * Y).trace < 0 := by
      unfold Y
      rwa [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    let r := -((B * Y).trace)⁻¹
    have hr : 0 ≤ r := (neg_nonneg.mpr (inv_nonpos.mpr ht.le))
    refine ⟨r • Y,(posSemidef_vecMulVec_self_star v).smul hr,?_⟩
    intro s
    simp only [negative,Rat.cast_neg,Rat.cast_one, Matrix.mul_smul, trace_smul,
      smul_eq_mul,r, neg_mul,inv_mul_cancel₀ ht.ne, le_refl]

theorem negative_sized (h₀ : (B).IsHermitian) :
    Sized (negative A₀) (M + 8) := by
  intro s
  refine ⟨h₀, (by decide : ratBinarySize (-1) ≤ 8).trans (by omega), ?_⟩
  intro i j
  have hi : ratBinarySize (A₀ i j) ≤ ∑ a, ratBinarySize (A₀ i a) :=
    single_le_sum (f := fun a => ratBinarySize (A₀ i a)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hj : (∑ a, ratBinarySize (A₀ i a)) ≤ ∑ c, ∑ a, ratBinarySize (A₀ c a) :=
    single_le_sum (f := fun c => ∑ a, ratBinarySize (A₀ c a))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  change ratBinarySize (A₀ i j) ≤ M + 8
  unfold denseSize
  omega

variable (p : Solver h)

def quick (dual : Bool) : Bool :=
  if dual then !(p.answer (negative A₀)) else decide (∀ i, b i = 0)

def quickCost (dual : Bool) : ℕ :=
  if dual then p.cost (negative A₀) else 0

theorem quick_iff (h₀ : (B).IsHermitian) (dual : Bool) :
    quick A₀ b p dual = true ↔ preliminary A₀ b dual = true := by
  rw [preliminary_iff A₀ b dual h₀]
  cases dual with
  | false => simp [quick, funext_iff]
  | true =>
    have hs := p.correct (negative A₀) (fun _ => h₀)
    simp only [quick, if_true, Bool.not_eq_true', ← Bool.not_eq_true,hs,
      negative_iff A₀ h₀, not_not]

def quickExp (h : ℕ) := exponent h + 3 * (h + 1)

theorem quick_bound (h₀ : (B).IsHermitian) (hn : 2 ≤ n) (hm : 1 ≤ m) (dual : Bool) :
    quickCost A₀ p dual ≤ (2 * M) ^ quickExp h := by
  unfold quickCost
  split
  · obtain ⟨hM,hnM,_⟩ := dense_dims A₀ b X (by omega) hm
    have he := bound p _ hn (by decide) (show 1 ≤ M + 8 by omega)
      (by omega) (negative_sized A₀ b X h₀)
    rw [mul_one] at he
    rw [quickExp,pow_add,pow_mul (2 * M) 3]
    refine he.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left ?_ _))
    rw [pow_succ]
    have h16 := Nat.pow_le_pow_left (show 4 ≤ 2 * M by omega) 2
    exact (show 2 * (M + 8) ≤ 4 ^ 2 * (2 * M) by omega).trans
      (Nat.mul_le_mul_right _ h16)
  · exact Nat.zero_le _

end SmoothedSDP.PK
