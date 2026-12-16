import SmoothedSDP.Lemma3

/-!
# Polynomial overhead for the two separate phases

A polynomial simulation slowdown is allowed before taking expectations.
The grid exponent is increased to absorb the cost of simulating the exact
branch. No bound on a higher moment is inferred from a first moment.
-/
noncomputable section
namespace SmoothedSDP.Work

variable {n m h ℓ d : ℕ}

def frontExp (h : ℕ) :=
  (6 * 266 + 1) * 3 + PK.quickExp h + 1 + (6 * 266 + 1) * approxExp h + 1

def degree (h d : ℕ) := 4 + 3 * frontExp h * d + 1 + 3 * L h * d

def totalDegree (h d : ℕ) := K h * d * 10000000000 + degree h d + 1

variable (alg : Algorithms h) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : RatTuple n m)
local notation "M" => denseSize A₀ b X

/-- Include reading the input, writing the accuracy request, preliminary
checking, and all sign work. An early success can only reduce this budget. -/
def frontWork (dual : Bool) :=
  let k := requestBits M
  (M + k) ^ 3 + PK.quickCost A₀ alg.pk dual + approxWork alg A₀ b X dual k

theorem front_bound [NeZero n] [NeZero m] (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) (hn : 2 ≤ n) (dual : Bool) :
    frontWork alg A₀ b X dual ≤ (2 * M) ^ frontExp h := by
  obtain ⟨hM,_,_⟩ := dense_dims A₀ b X (NeZero.pos n) (NeZero.pos m)
  have hb : 2 ≤ 2 * M := by omega
  have hk : M + requestBits M ≤ (2 * M) ^ (6 * 266 + 1) := by
    have h₁ := Nat.le_self_pow (by decide : (6 * 266 : ℕ) ≠ 0) (2 * M)
    unfold requestBits
    rw [pow_succ (2 * M) (6 * 266)]
    exact le_trans (by omega : _ ≤ (2 * M) ^ (6 * 266) * 2) (Nat.mul_le_mul_left _ hb)
  have hf := ((lemma3 alg A₀ b X hX h₀ hn dual).1 (requestBits M)).2
  have hs := PK.quick_bound A₀ b X alg.pk h₀ hn (NeZero.pos m) dual
  have hinit := Nat.pow_le_pow_left hk 3
  have happrox := hf.trans (Nat.pow_le_pow_left hk (approxExp h))
  rw [← pow_mul] at hinit happrox
  exact combine hb (combine hb hinit hs) happrox

/-- Input-copy allowance followed by the sign phase, and then the exact
phase only if necessary. Use d=1 for the direct operation charge. -/
def charge [NeZero m] (dual : Bool) (d : ℕ) :=
  4 * M + 5 + (frontWork alg A₀ b X dual) ^ d +
    if fast alg A₀ b X dual = none then (exactWork alg A₀ b X dual) ^ d else 0

/-- Upper bounds on both phases, valid on each ordinary rational input. -/
theorem phases [NeZero n] [NeZero m] (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) (hn : 2 ≤ n) (dual : Bool)
    (d N : ℕ) (hN : 2 ≤ N) (hs : M ≤ 4 * N) :
    4 * M + 5 + (frontWork alg A₀ b X dual) ^ d ≤ (2 * N) ^ degree h d ∧
    (exactWork alg A₀ b X dual) ^ d ≤ (2 * n) ^ (K h * d * m) * (2 * N) ^ degree h d := by
  have hb : 2 ≤ 2 * N := by omega
  have hp {a : ℕ} : ((2 * M) ^ a) ^ d ≤ (2 * N) ^ (3 * a * d) := by
    rw [pow_mul (2 * N) _ d]
    exact Nat.pow_le_pow_left (size_pow hb (by omega)) _
  constructor
  · have hc : 4 * M + 5 ≤ (2 * N) ^ 4 := by
      rw [show 4 = 1 + 3 by decide, pow_add, pow_one]
      exact (show _ ≤ 2 * N * 4 ^ 3 by omega).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hf := Nat.pow_le_pow_left (front_bound alg A₀ b X hX h₀ hn dual) d
    exact (combine hb hc (hf.trans hp)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold degree; omega))
  · have he := (lemma3 alg A₀ b X hX h₀ hn dual).2.2
    refine (Nat.pow_le_pow_left he d).trans ?_
    rw [mul_pow, ← pow_mul, mul_right_comm (K h) m d]
    exact Nat.mul_le_mul_left _ (hp.trans
      (Nat.pow_le_pow_right (by omega) (by unfold degree; omega)))

end SmoothedSDP.Work
