import SmoothedSDP.BitExpectation
import SmoothedSDP.QEDual
import SmoothedSDP.WeakReduce

/-!
# Explicit bit charges for the exact test of Lemma 3

All routines are fixed before the dimensions, input data and grid.
One exponent h may be chosen large enough for all external bounds.
-/
noncomputable section
namespace SmoothedSDP

/-- Generic external algorithms, including elementary bit charges. -/
structure Algorithms (h : ℕ) where
  pk : PK.Solver h
  qe : QE.Solver h
  arith : QE.Preparation h
  weak : Weak.Oracle h

namespace Work
variable {B x y a b : ℕ}

theorem combine (hB : 2 ≤ B) (hx : x ≤ B ^ a) (hy : y ≤ B ^ b) :
    x + y ≤ B ^ (a + b + 1) := by
  have h₁ : x ≤ B ^ (a + b) := hx.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₂ : y ≤ B ^ (a + b) := hy.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((mul_two _).symm.le.trans
    (Nat.mul_le_mul_left _ hB))

theorem sum_bound {ι : Type} [Fintype ι] (f : ι → ℕ) {t u : ℕ}
    (hc : Fintype.card ι ≤ B ^ t) (hf : ∀ i, f i ≤ B ^ u) :
    ∑ i, f i ≤ B ^ (t + u) := by
  rw [pow_add]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

def K (h : ℕ) := PK.exponent h + QE.Kdual h
def L (h : ℕ) := (h + 1) + QE.Ldual h + 3

variable {h n m : ℕ} (alg : Algorithms h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)
local notation "M" => denseSize A₀ b X

/-- The dual answer uses the output table from the interpolation run. -/
def exactAnswer (dual : Bool) :=
  if dual then alg.qe.answer (QE.readout (QE.run alg.arith A₀ b X).1)
  else alg.pk.answer (primalSystem b X)

/-- Include a scan and the two signed copies for the primal reduction. -/
def exactWork (dual : Bool) :=
  (2 * M) ^ 2 + if dual then QE.dualCost alg.arith alg.qe A₀ b X
    else alg.pk.cost (primalSystem b X)

theorem exact_spec (hn : 2 ≤ n) (hm : 1 ≤ m) (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) (dual : Bool) :
    (exactAnswer alg A₀ b X dual = true ↔ feasible (realTuple X)
      (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual) ∧
    exactWork alg A₀ b X dual ≤ (2 * n) ^ (K h * m) * (2 * M) ^ L h := by
  obtain ⟨hM,_,_⟩ := dense_dims A₀ b X (by omega) hm
  obtain ⟨hp,ht⟩ := PK.primal_exact A₀ b X alg.pk hn hm hX
  obtain ⟨hd,hu⟩ := QE.dual_test alg.arith alg.qe A₀ b X hn hm hX h₀
  constructor
  · cases dual with
    | false => exact hp.trans (primal_system_iff b X)
    | true => exact hd
  let H := (2 * n) ^ (K h * m)
  have hh : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  let l := (h + 1) + QE.Ldual h + 2
  have hx : (2 * M) ^ 2 ≤ H * (2 * M) ^ l := by
    exact (Nat.pow_le_pow_right (by omega : 0 < 2 * M) (by unfold l; omega : 2 ≤ l)).trans
      (Nat.le_mul_of_pos_left _ hh)
  unfold exactWork
  refine le_trans (Nat.add_le_add hx (show _ ≤ H * (2 * M) ^ l from ?_)) ?_
  · split
    · exact hu.trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by unfold K; omega)))
        (Nat.pow_le_pow_right (by omega) (by unfold l; omega)))
    · exact ht.trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by unfold K; omega)))
        (Nat.pow_le_pow_right (by omega) (by unfold l; omega)))
  · change _ ≤ H * (2 * M) ^ (l + 1)
    rw [pow_succ (2 * M) l, ← mul_assoc, ← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)

end Work
end SmoothedSDP
