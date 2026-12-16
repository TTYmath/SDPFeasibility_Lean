import SmoothedSDP.Fallback
import SmoothedSDP.MaxWork
import SmoothedSDP.SlackWork

/-!
# Charging every weak optimization call and rational comparison

The work includes input reading, explicit generation of the affine
equations, all face calls, a scan for the maximum and the final comparison.
-/
noncomputable section
namespace SmoothedSDP.Work
open Finset

variable {n m h : ℕ}

def faceExp (h : ℕ) := 3 + Weak.Lweak h + maxExponent h + 1
def approxExp (h : ℕ) := slackExponent h + faceExp h + 1

def faceWork {ι : Type} [Fintype ι] (h : ℕ) (est : ι → ℚ) (cost : ι → ℕ) (k : ℕ) :=
  (∑ i, cost i) + maxWork h est k

theorem faceWork_bound {ι : Type} [Fintype ι] (h : ℕ) (est : ι → ℚ) (cost : ι → ℕ)
    (k : ℕ) {B : ℕ} (hB : 2 ≤ B) (hc : Fintype.card ι ≤ B ^ 3) (hk : k ≤ B)
    (ho : ∀ i, cost i ≤ B ^ Weak.Lweak h)
    (he : ∀ i, ratBinarySize (est i) ≤ B ^ Weak.Lout h) :
    faceWork h est cost k ≤ B ^ faceExp h :=
  combine hB (sum_bound cost hc ho) (maxWork_bound h est k hB hc hk he)

/-- Running the explicit scan in any order computes the planned answer. -/
theorem scan_spec {ι : Type} [Fintype ι] [Nonempty ι] (h : ℕ) (est : ι → ℚ)
    (cost : ι → ℕ) (k : ℕ) (dual : Bool) (is : List ι)
    (hc : ∀ i, i ∈ is) (hn : is.Nodup) :
    (let u := compareFaces h k (is.map est)
     (u.1.bind fun z => if z.2 then
        some (if dual then decide (0 < z.1) else decide (z.1 < 0))
       else none) = certify dual (faceEstimate est) k ∧
     (∑ i, cost i) + u.2 ≤ faceWork h est cost k) := by
  obtain ⟨he,ht⟩ := maxWork_correct h est k hc hn
  refine ⟨?_, Nat.add_le_add_left ht _⟩
  simp only [he,Option.bind_some,decide_eq_true_eq,certify]
  rcases le_or_gt |faceEstimate est| (tolerance k) with hle|hlt
  · simp only [if_pos hle,if_neg hle.not_gt]
  · simp only [if_neg hlt.not_ge,if_pos hlt]

variable (alg : Algorithms h) (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (b : Fin m → ℚ) (X : RatTuple n m)
local notation "M" => denseSize A₀ b X

def approxWork (dual : Bool) (k : ℕ) : ℕ :=
  slackWork A₀ b X h +
    if dual then faceWork h (fun f => alg.weak.dualEst A₀ b X f k)
      (fun f => alg.weak.dualCost A₀ b X f k) k
    else faceWork h (fun f => alg.weak.primalEst A₀ b X f k)
      (fun f => alg.weak.primalCost A₀ b X f k) k

theorem approx_bound [NeZero n] [NeZero m] (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) (dual : Bool) (k : ℕ) :
    approxWork alg A₀ b X dual k ≤ (M + k) ^ approxExp h := by
  obtain ⟨hM,_,hm⟩ := dense_dims A₀ b X (NeZero.pos n) (NeZero.pos m)
  have hb : 2 ≤ M + k := by omega
  have hc : 2 * m + 1 ≤ (M + k) ^ 3 := by
    rw [show 3 = 1 + 2 from rfl,pow_add,pow_one]
    exact (show 2 * m + 1 ≤ (M + k) * 2 ^ 2 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  have hs := (slackCertificate A₀ b X (NeZero.pos n) (NeZero.pos m) h).1
  unfold approxWork
  refine combine hb (hs.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)) ?_
  split
  · exact faceWork_bound _ _ _ _ hb (by rwa [card_dual_faces]) (by omega)
      (fun f => (alg.weak.dual A₀ b X h₀ hX f k).2)
      (fun f => alg.weak.dual_length A₀ b X h₀ hX le_rfl f k)
  · exact faceWork_bound _ _ _ _ hb (by rw [card_primal_faces]; omega) (by omega)
      (fun f => (alg.weak.primal A₀ b X h₀ hX f k).2)
      (fun f => alg.weak.primal_length A₀ b X h₀ hX le_rfl f k)

end SmoothedSDP.Work
