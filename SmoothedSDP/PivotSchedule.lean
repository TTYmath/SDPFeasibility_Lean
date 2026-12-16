import SmoothedSDP.PlanCount
import SmoothedSDP.CoreCounts
import SmoothedSDP.PivotInput
import SmoothedSDP.PivotOrder
import SmoothedSDP.BandShape

/-!
# Pivot plans for unordered pairs of matrix indices

Assign each entry to the first band that contains one of its two
indices. For a fixed shape and permutation this determines a plan.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Matrix
variable {n m i e N A : ℕ} {W ξ β D t : ℝ}

namespace BandShape
variable (b : BandShape n m) (σ : Equiv.Perm (Fin n))

def total := coreSize n (b.k (levels m))

def excess (i : ℕ) := (coreSize n (b.k (i+1)) - m) - (coreSize n (b.k i) - m)

theorem dim_le : n ≤ b.total := le_coreSize b.nonempty (b.bounded _)

private def pos (q : Fin (triangleDim n)) : ℕ :=
  Sym2.lift ⟨fun i j => min (σ.symm i).val (σ.symm j).val,
    fun _ _ => min_comm _ _⟩ ((Fintype.equivFin _).symm q)

private theorem pos_eq (a c : Fin n) :
    pos σ (triangleIndex n a c) = min (σ.symm a).val (σ.symm c).val := by
  rw [pos, triangleIndex, Equiv.symm_apply_apply]
  rfl

private theorem exists_band (q : Fin (triangleDim n)) :
    ∃ i, i = levels m ∨ pos σ q < b.k (i+1) := ⟨levels m,Or.inl rfl⟩

def band (q : Fin (triangleDim n)) := Nat.find (b.exists_band σ q)

theorem band_le (q : Fin (triangleDim n)) : b.band σ q ≤ levels m :=
  Nat.find_min' (b.exists_band σ q) (Or.inl rfl)

theorem band_lt (hi : i ≤ levels m) (a c : Fin n) :
    b.band σ (triangleIndex n a c) < i ↔
      (σ.symm a).val < b.k i ∨ (σ.symm c).val < b.k i := by
  rw [← min_lt_iff, ← pos_eq]
  constructor
  · intro h
    have hx : b.band σ (triangleIndex n a c) = levels m ∨
        pos σ (triangleIndex n a c) < b.k (b.band σ (triangleIndex n a c)+1) :=
      Nat.find_spec (b.exists_band σ _)
    exact (hx.resolve_left (by omega)).trans_le (b.mono h)
  · intro h
    cases i with
    | zero => rw [b.zero] at h; omega
    | succ i => exact Nat.lt_succ_of_le (Nat.find_min' (b.exists_band σ _) (Or.inr h))

def plan : PivotPlan n m (triangleDim n) where
  idx := triangleIndex n
  a j := (triangleIndex_surjective j).choose
  b j := (triangleIndex_surjective j).choose_spec.choose
  entry j := (triangleIndex_surjective j).choose_spec.choose_spec
  width := b.k
  u i := «prefix» σ (b.k i) (b.bounded i)
  inj i := prefix_injective _ _ _
  stage := b.band σ
  last := b.band_le σ
  covered := by
    intro i hi l k
    apply Nat.le_of_lt_succ
    apply (b.band_lt σ (show i+1 ≤ levels m from hi) _ _).mpr
    left
    rw [«prefix», Equiv.symm_apply_apply]
    exact l.isLt

theorem count_order {Ω : Type}
    (d : LabelParameters n m (triangleDim n) e N A W ξ β D)
    (S : Finset Ω) (c : Ω → LabelCode e (triangleDim n))
    (hg : ∀ x ∈ S, GoodLabels n m N A W ξ β D (c x))
    (hf : ∀ x ∈ S, (b.plan σ).Fits N A t (c x)) :
    ((S.image (fun x => (c x).basis.col)).card : ℝ) ≤
      (n : ℝ) ^ (80 * e * m) * W ^ (131 * (e : ℝ) * ξ * m) * D ^ (min m b.total) *
        ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (b.excess i) := by
  obtain ⟨early, hst, hc, he⟩ := core_counts (m := m) σ b.k (b.plan σ).stage
    (fun i _ => b.bounded i) (fun _ hi => b.band_lt σ hi)
  refine ((b.plan σ).fixed_plan_count d S c early hst hc hg hf).trans_eq ?_
  exact congrArg (fun z : ℝ => (n : ℝ) ^ (80 * e * m) *
    W ^ (131 * (e : ℝ) * ξ * m) * D ^ (min m b.total) * z)
    (prod_congr rfl fun i hi => congrArg (fun l : ℕ => (W ^ (extraRate m β i)) ^ l)
      (he i (mem_range.mp hi)))

end BandShape
end SmoothedSDP.Lattice
