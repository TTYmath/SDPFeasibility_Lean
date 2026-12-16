import SmoothedSDP.QECost

/-!
# Dual exact test under one-block and bit operation bounds

A dense table is read as n polynomials. Each slot is a coefficient,
so this readout specifies the encoding and does not require polynomial
arithmetic. The bound combines the charged table sweep and the solver.
-/

noncomputable section
namespace SmoothedSDP.QE
open Finset MvPolynomial

variable {n m h : ℕ}

def tailPower (v : Fin m → Fin (n + 1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (v i).val

theorem tailPower_injective : Function.Injective (tailPower (n := n) (m := m)) := by
  intro u v huv
  funext i
  apply Fin.ext
  simpa [tailPower] using DFunLike.congr_fun huv i

def slot (j : Fin n) (v : Fin m → Fin (n + 1)) : Point n m :=
  Fin.cons j.castSucc v

theorem slot_exponent (j : Fin n) (v : Fin m → Fin (n + 1)) :
    exponent (slot j v) = Finsupp.cons j.val (tailPower v) := by
  ext i
  cases i using Fin.cases <;> simp [slot, exponent, tailPower]

def readout (T : Buffer n m) : System n m := fun j =>
  ∑ v : Fin m → Fin (n + 1), monomial (tailPower v) (T (slot j v))

variable (p : Preparation h) (q : Solver h)
variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

theorem readout_eq : readout (run p A₀ b X).1 = dualSystem A₀ X := by
  funext j
  apply MvPolynomial.ext
  intro a
  rw [readout, coeff_sum]
  by_cases ha : ∃ v : Fin m → Fin (n + 1), tailPower v = a
  · obtain ⟨v,rfl⟩ := ha
    rw [sum_eq_single v, coeff_monomial, if_pos rfl]
    · exact run_entry p A₀ b X _ _ _ (slot_exponent j v)
    · intro w _ hw
      rw [coeff_monomial, if_neg (tailPower_injective.ne hw)]
    · simp
  · rw [sum_eq_zero (fun v _ => by rw [coeff_monomial, if_neg (fun he => ha ⟨v,he⟩)])]
    symm
    by_contra he
    obtain ⟨u,hu,_⟩ := table_complete A₀ X j a he
    apply ha
    refine ⟨fun i => u i.succ, ?_⟩
    ext i
    simpa [exponent, tailPower] using DFunLike.congr_fun hu i.succ

def Kdual (h : ℕ) := 4 + h + h * h
def Ldual (h : ℕ) := 5 + 5 * h + 1

def dualCost : ℕ :=
  (run p A₀ b X).2 + q.cost (readout (run p A₀ b X).1)

theorem dual_exact (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (q.answer (dualSystem A₀ X) = true ↔ polynomialFeasible (dualSystem A₀ X)) ∧
      dualCost p q A₀ b X ≤
        (2 * n) ^ (Kdual h * m) * (2 * denseSize A₀ b X) ^ (Ldual h) := by
  refine ⟨q.correct _, ?_⟩
  have hn' : 1 ≤ n := by omega
  have hM := hn'.trans (dims A₀ b X hn' hm).1
  let T := (2 * n) ^ (Kdual h * m) * (2 * denseSize A₀ b X) ^ (5 + 5 * h)
  have hp : (run p A₀ b X).2 ≤ T :=
    (preparation_bound p A₀ b X hn' hm).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by unfold Kdual; omega))))
  have hq : q.cost (dualSystem A₀ X) ≤ T :=
    (dual_solve_bound A₀ b X q hn hm).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by unfold Kdual; omega)))
      (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [dualCost, readout_eq]
  refine (Nat.add_le_add hp hq).trans ?_
  rw [← mul_two, Ldual, pow_succ, ← mul_assoc]
  exact Nat.mul_le_mul_left T (by omega)

/-- Applying the explicit readout gives the mathematical dual predicate
for symmetric inputs and the same charged cost bound. -/
theorem dual_test (hn : 2 ≤ n) (hm : 1 ≤ m) (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    (q.answer (readout (run p A₀ b X).1) = true ↔
        Sign.Dual (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))) ∧
      dualCost p q A₀ b X ≤
        (2 * n) ^ (Kdual h * m) * (2 * denseSize A₀ b X) ^ (Ldual h) := by
  obtain ⟨h₁,h₂⟩ := dual_exact p q A₀ b X hn hm
  rw [readout_eq]
  exact ⟨h₁.trans (dual_system_iff A₀ X hX h₀),h₂⟩

end SmoothedSDP.QE
