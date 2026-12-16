import SmoothedSDP.ExactSystems

/-!
# The one-block decision interface and the dual input

The operation and intermediate length bounds of the one-block algorithm
are hypotheses on integer polynomial systems. The sign bit is counted in
the input coefficient length. Costs below are natural numbers.
-/

namespace SmoothedSDP.QE
open MvPolynomial

abbrev System (s m : ℕ) := Fin s → MvPolynomial (Fin m) ℤ

variable {s n m h : ℕ}

def Sized (F : System s m) (d τ : ℕ) : Prop :=
  ∀ i, (F i).totalDegree ≤ d ∧ ∀ a, (coeff a (F i)).natAbs.size + 1 ≤ τ

/-- External one-block solver. The operation count includes setup, and the
last field accounts for the bit cost per operation at the maximum length. -/
structure Solver (h : ℕ) where
  answer : ∀ {s m : ℕ}, System s m → Bool
  operations : ∀ {s m : ℕ}, System s m → ℕ
  bits : ∀ {s m : ℕ}, System s m → ℕ
  cost : ∀ {s m : ℕ}, System s m → ℕ
  correct : ∀ {s m : ℕ} (F : System s m), answer F = true ↔ polynomialFeasible F
  bounds : ∀ {s m d τ : ℕ} (F : System s m), 1 ≤ s → 1 ≤ m → 2 ≤ d →
    1 ≤ τ → Sized F d τ →
    operations F ≤ s ^ (m + 1) * d ^ (h * m) ∧ bits F ≤ (1 + τ) * d ^ (h * m)
  bitCost : ∀ {s m : ℕ} (F : System s m), cost F ≤ operations F * (1 + bits F) ^ h

theorem Solver.bound (q : Solver h) (F : System s m) {d τ : ℕ} (hs : 1 ≤ s)
    (hm : 1 ≤ m) (hd : 2 ≤ d) (hτ : 1 ≤ τ) (hf : Sized F d τ) :
    q.cost F ≤ s ^ (m + 1) * d ^ ((h + h * h) * m) * (2 + τ) ^ h := by
  obtain ⟨ho,hb⟩ := q.bounds F hs hm hd hτ hf
  have hb' : 1 + q.bits F ≤ (2 + τ) * d ^ (h * m) := by
    rw [show 2 + τ = 1 + (1 + τ) by omega, add_mul, one_mul]
    exact Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) hb
  refine (q.bitCost F).trans ?_
  calc
    _ ≤ (s ^ (m + 1) * d ^ (h * m)) * ((2 + τ) * d ^ (h * m)) ^ h := by gcongr
    _ = _ := by
      rw [mul_pow, ← pow_mul, show (h + h * h) * m = h * m + h * m * h by ring,
        pow_add]
      ring

def coeffBits (M : ℕ) := M ^ 4 + 2 * M ^ 3 + 8 * M ^ 2 + 4 * M + 2

theorem coeffBits_bound {M : ℕ} (hM : 1 ≤ M) : 2 + coeffBits M ≤ (2 * M) ^ 5 := by
  have h1 := Nat.pow_le_pow_right hM (by decide : 1 ≤ 5)
  have h2 := Nat.pow_le_pow_right hM (by decide : 2 ≤ 5)
  have h3 := Nat.pow_le_pow_right hM (by decide : 3 ≤ 5)
  have h4 := Nat.pow_le_pow_right hM (by decide : 4 ≤ 5)
  rw [pow_one] at h1
  rw [mul_pow, coeffBits]
  omega

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

theorem dims (hn : 1 ≤ n) (hm : 1 ≤ m) :
    n ≤ denseSize A₀ b X ∧ m ≤ denseSize A₀ b X := by
  obtain ⟨h₁, h₂, _⟩ := gridSize_bounds A₀ b X hn hm
    (show gridSize A₀ b X 0 ≤ denseSize A₀ b X by simp [gridSize])
  exact ⟨h₁,h₂⟩

theorem dual_sized (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Sized (dualSystem A₀ X) n (coeffBits (denseSize A₀ b X)) := by
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  intro j
  obtain ⟨hd,hb⟩ := dual_system_size A₀ b X j
  exact ⟨hd.trans (Nat.sub_le _ _), fun a => Nat.succ_le_succ (hb a)⟩

theorem dual_solve_bound (q : Solver h) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    q.cost (dualSystem A₀ X) ≤
      (2 * n) ^ ((2 + h + h * h) * m) * (2 * denseSize A₀ b X) ^ (5 * h) := by
  have hn' : 1 ≤ n := by omega
  have hM := hn'.trans (dims A₀ b X hn' hm).1
  refine (q.bound _ hn' hm hn (by unfold coeffBits; omega) (dual_sized A₀ b X hn' hm)).trans ?_
  rw [← pow_add, pow_mul (2 * denseSize A₀ b X)]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : n ≤ 2 * n) _).trans
    (Nat.pow_le_pow_right (by omega) (by rw [add_assoc 2, add_mul 2]; omega)))
    (Nat.pow_le_pow_left (coeffBits_bound hM) _)

end SmoothedSDP.QE
