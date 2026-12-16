import SmoothedSDP.TestWork
import SmoothedSDP.WeakLength

/-!
# One sign test at a precision computed from the realized tuple

The value of k controls the dyadic error 2⁻ᵏ. All comparisons use
rationals. The exact fallback is needed only if the sign is inconclusive.
-/
namespace SmoothedSDP.Work
open Sign PK

variable {n m h : ℕ}

def certify (dual : Bool) (q : ℚ) (k : ℕ) : Option Bool :=
  if |q| ≤ tolerance k then none
  else some (if dual then decide (0 < q) else decide (q < 0))

theorem certify_none (dual : Bool) (q : ℚ) (k : ℕ) :
    certify dual q k = none ↔ |(q : ℝ)| ≤ ((2 : ℝ) ^ k)⁻¹ := by
  rw [← tolerance_cast]
  simp [certify, ← Rat.cast_abs]

theorem certify_some (dual : Bool) (q : ℚ) (k : ℕ) (a : Bool) :
    (certify dual q k).getD a = true ↔
      decision dual q (2 * ((2 : ℝ) ^ k)⁻¹) (a = true) := by
  have hc : |q| ≤ tolerance k ↔ |(q : ℝ)| ≤ ((2 : ℝ) ^ k)⁻¹ := by
    rw [← tolerance_cast, ← Rat.cast_abs, Rat.cast_le]
  rw [decision,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),certify]
  simp only [hc]
  split
  · rfl
  · cases dual <;> simp

noncomputable section

variable [NeZero n] [NeZero m] (alg : Algorithms h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)
local notation "M" => denseSize A₀ b X
local notation "v" => (fun i => (b i : ℝ))
local notation "B" => A₀.map (Rat.cast : ℚ → ℝ)

/-- All outputs at an arbitrary requested number of bits. -/
def estimate (dual : Bool) (k : ℕ) : ℚ :=
  if dual then faceEstimate (fun f => alg.weak.dualEst A₀ b X f k)
  else faceEstimate (fun f => alg.weak.primalEst A₀ b X f k)

def value (hX : ∀ i, (realTuple X i).IsHermitian) (h₀ : (B).IsHermitian) (dual : Bool) : ℝ :=
  if dual then fD hX h₀ else fP hX v

theorem estimate_error (hX : ∀ i, (realTuple X i).IsHermitian) (h₀ : (B).IsHermitian)
    (dual : Bool) (k : ℕ) :
    |(estimate alg A₀ b X dual k : ℝ) - value A₀ b X hX h₀ dual| ≤ ((2 : ℝ) ^ k)⁻¹ := by
  cases dual with
  | false =>
    exact primal_face_estimate A₀ b X hX (fun f => alg.weak.primalEst A₀ b X f k)
      (fun f => (alg.weak.primal A₀ b X h₀ hX f k).1)
  | true =>
    exact dual_face_estimate A₀ b X h₀ hX (fun f => alg.weak.dualEst A₀ b X f k)
      (fun f => (alg.weak.dual A₀ b X h₀ hX f k).1)

/-- The two programs receive only the realized instance. -/
def fast (dual : Bool) : Option Bool :=
  if quick A₀ b alg.pk dual then some true else
    certify dual (estimate alg A₀ b X dual (requestBits M)) (requestBits M)

def decideSDP (dual : Bool) : Bool :=
  match fast alg A₀ b X dual with
  | some a => a
  | none => exactAnswer alg A₀ b X dual

omit [NeZero n] in
theorem decideSDP_eq (dual : Bool) :
    decideSDP alg A₀ b X dual =
      (fast alg A₀ b X dual).getD (exactAnswer alg A₀ b X dual) := by
  unfold decideSDP
  cases fast alg A₀ b X dual <;> rfl

theorem correct (hX : ∀ i, (realTuple X i).IsHermitian) (h₀ : (B).IsHermitian)
    (hn : 2 ≤ n) (dual : Bool) :
    decideSDP alg A₀ b X dual = true ↔ feasible (realTuple X) B v dual := by
  rw [decideSDP_eq,fast]
  split
  · rename_i hp
    exact iff_of_true rfl (preliminary_feasible A₀ b h₀ dual
      ((quick_iff A₀ b alg.pk h₀ dual).mp hp) X)
  · rw [certify_some]
    have he := (exact_spec alg A₀ b X hn (NeZero.pos m) hX h₀ dual).1
    have hr := estimate_error alg A₀ b X hX h₀ dual (requestBits M)
    have herr : |(estimate alg A₀ b X dual (requestBits M) : ℝ) - value A₀ b X hX h₀ dual| ≤
        2 * ((2 : ℝ) ^ requestBits M)⁻¹ / 2 := by
      rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    cases dual with
    | false => exact primal_decision hX v herr he
    | true => exact dual_decision hX h₀ herr he

theorem value_on_grid {ℓ : ℕ} (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (B).IsHermitian) (dual : Bool) (U : Perturbation n m ℓ) :
    |(estimate alg A₀ b (perturbedRat X U) dual (requestBits
      (denseSize A₀ b (perturbedRat X U))) : ℝ) - statistic hX h₀ v dual U| ≤
      ((2 : ℝ) ^ requestBits (denseSize A₀ b (perturbedRat X U)))⁻¹ := by
  have hcast : realTuple (perturbedRat X U) = perturbed (realTuple X) U := cast_perturbedRat X U
  have hs : ∀ i, (realTuple (perturbedRat X U) i).IsHermitian := hcast.symm ▸ symmetric hX U
  have he := estimate_error alg A₀ b _ hs h₀ dual (requestBits (denseSize A₀ b (perturbedRat X U)))
  have same {Y Z : InputTuple n m} (eq : Y = Z)
      (hY : ∀ i, (Y i).IsHermitian) (hZ : ∀ i, (Z i).IsHermitian) :
      (if dual then fD hY h₀ else fP hY v) = (if dual then fD hZ h₀ else fP hZ v) := by
    subst Z
    rfl
  rw [value,same hcast hs (symmetric hX U)] at he
  exact he

end
end SmoothedSDP.Work
