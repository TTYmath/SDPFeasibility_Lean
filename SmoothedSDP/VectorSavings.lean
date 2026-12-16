import SmoothedSDP.XRates

/-!
# Equations (31) and (32)

The rank indexed by q in range m is rank q+1 in the paper. The added
zero implements the convention for an empty maximum. Both right sides
are computed from the savings used by the conditional probability proofs.
-/
noncomputable section
namespace SmoothedSDP.Lattice.XShape
open Finset Scales Savings

variable {n m e : ℕ} {β : ℝ} (k : XShape n m)

/-- Forward maximum in (31), with rank q+1. -/
def maxV (β : ℝ) (q : ℕ) : ℝ :=
  sSup (insert 0 {v : ℝ | ∃ i < levels m, q+1 ≤ k.h i ∧ v = phi β (depth m) (i+1)})

/-- Reverse maximum in (32), with rank q+1. -/
def maxP (β : ℝ) (q : ℕ) : ℝ :=
  sSup (insert 0 {v : ℝ | ∃ i < levels m, k.h i < q+1 ∧ v = psi β (depth m) (i+1)})

theorem sum_maxV (hβ : 0 ≤ β) :
    ∑ q ∈ range m, k.maxV β q =
      forward (levels m) (phi β (depth m)) (fun i => min m (k.h i)) := by
  have hd : Monotone (fun i => m - k.h i) :=
    fun _ _ hij => Nat.sub_le_sub_left (k.h_anti hij) _
  have hh : (fun i => min m (k.h i)) = (fun i => m - (m - k.h i)) := by
    funext i
    omega
  rw [hh,saving (phi_mono m hβ) (by simp [phi]) hd]
  apply sum_congr rfl
  intro q hq
  have hqm := mem_range.mp hq
  unfold maxV
  simp only [show ∀ i, q+1 ≤ k.h i ↔ q < m - (m - k.h i) from fun i => by omega]

theorem sum_maxP (hβ : 0 ≤ β) :
    ∑ q ∈ range m, k.maxP β q =
      backward (levels m) (reversePsi m β) (fun i => m - k.h i) := by
  let L := levels m
  let ψ := reversePsi m β
  let α := fun i => ψ (L-i)
  let d := fun i => k.h (L-1-i)
  have ha : Monotone α := fun _ _ h => reversePsi_antitone m hβ (Nat.sub_le_sub_left h _)
  have hd : Monotone d := fun _ _ h => k.h_anti (Nat.sub_le_sub_left h _)
  have h0 : α 0 = 0 := reversePsi_last m β
  have heq : backward L ψ (fun i => m - k.h i) =
      forward L α (fun i => m - d i) := by
    unfold backward forward
    rw [← sum_range_reflect (fun i => (ψ i - ψ (i+1)) * ((m - k.h i : ℕ) : ℝ))]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    dsimp only [α,d]
    rw [show L-(i+1) = L-1-i by omega,show L-i = L-1-i+1 by omega]
  rw [heq, saving ha h0 hd, ← sum_range_reflect (fun q => k.maxP β q)]
  apply sum_congr rfl
  intro q hq
  have hqm := mem_range.mp hq
  unfold maxP
  apply congrArg sSup
  apply congrArg (insert (0 : ℝ))
  ext v
  change (∃ i < L, k.h i < m-1-q+1 ∧ v = psi β (depth m) (i+1)) ↔
    (∃ j < L, q < m - d j ∧ v = α (j+1))
  have hα (j) (hj : j < L) : α (j+1) = psi β (depth m) (L-1-j+1) := by
    rw [show α (j+1) = reversePsi m β (L-1-j) by
          unfold α ψ
          rw [show L-(j+1) = L-1-j by omega]]
    rw [reversePsi,if_pos (show L-1-j < levels m by change L-1-j < L; omega)]
  constructor
  · rintro ⟨i,hi,hc,rfl⟩
    refine ⟨L-1-i,by omega,?_,?_⟩
    · rw [show d (L-1-i) = k.h i by unfold d; rw [show L-1-(L-1-i) = i by omega]]
      omega
    · rw [hα _ (by omega),show L-1-(L-1-i) = i by omega]
  · rintro ⟨j,hj,hc,rfl⟩
    unfold d at hc
    exact ⟨L-1-j,by omega,by omega,hα j hj⟩

/-- Equation (31) with the cost of the e+1 distinguished coordinates. -/
theorem equation31 (e : ℕ) (hβ : 0 ≤ β) :
    (∑ q ∈ range m, k.maxV β q) - ((e : ℝ) + 1) * (β + 1) ≤ k.sV e β := by
  rw [k.sum_maxV hβ,sub_le_iff_le_add]
  refine (forward_loss (l := e + 1) (phi_mono m hβ) (by simp [phi])
    (r := fun i => k.h i - e - 1) (fun _ _ => by omega)).trans ?_
  unfold sV
  apply add_le_add le_rfl
  rw [mul_comm,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (phi_end m β) (by positivity)

/-- Equation (32) for the reverse order and m−e independent rows. -/
theorem equation32 (e : ℕ) (hβ : 0 ≤ β) :
    (∑ q ∈ range m, k.maxP β q) - (2 * (e : ℝ) + 2) * (β + 1) ≤ k.sP e β := by
  rw [k.sum_maxP hβ,sub_le_iff_le_add]
  refine (backward_loss (l := 2 * e + 2) (reversePsi_antitone m hβ)
    (reversePsi_last m β) (r := fun i => m - k.h i - 2 * e - 2) (fun _ _ => by omega)).trans ?_
  unfold sP
  apply add_le_add le_rfl
  rw [mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_left (reversePsi_bounds hβ (levels_pos m)).2 (by positivity)

end SmoothedSDP.Lattice.XShape
