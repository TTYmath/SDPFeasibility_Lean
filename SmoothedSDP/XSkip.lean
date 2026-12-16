import SmoothedSDP.XSecondRate

/-!
# Omitting saturated stages in Section 5

A stage with all recorded pivots small contributes no saving. There the
parameters may be arbitrary residual functions admitting the required
approximations at every later retained band. No description is needed.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Finset Scales Multi

variable {n m N s e : ℕ} {β W : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Y : ℕ → Type}

namespace XShape
variable (k : XShape n m) (N s : ℕ) (W : ℝ) (R : ∀ i, Y i → Fin (m - e) → Ω → ℝ)

structure Layer (J : ℕ) (Ω : Type) where
  space : Type
  row : space → Fin J → Ω → ℝ

def Tracks (i : ℕ) (F : Fin (m - e) → Ω → ℝ) : Prop :=
  ∀ j, i ≤ j → j < levels m → k.r < k.a j → ∃ p : Y j,
    ∀ l z, |R j p l z - F l z| ≤ (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m j

def layer (i : ℕ) : Layer (m - e) Ω :=
  if k.r < k.a i then ⟨Y i,R i⟩
  else ⟨{F // k.Tracks N s W R i F}, fun p => p.val⟩

def Reaches (F : Fin (m - e) → Ω → ℝ) : Prop :=
  (k.r < k.a 0 → ∃ p : Y 0, R 0 p = F) ∧
  (k.a 0 = k.r → k.Tracks N s W R 0 F)

def HitP (β : ℝ) (y : Fin (m - e) → Ω) : Prop :=
  ∃ F, k.Reaches N s W R F ∧ (∀ j, |F j (y j)| ≤ testRadius N s m 0) ∧
    ∀ i < levels m, ∀ j, Grid.prob (fun z => |F j z| ≤ 4 * testRadius N s m i) ≤
      W ^ (-psi β (depth m) (i+1))

omit [Fintype Ω] [Nonempty Ω] in
theorem layer_move
    (move : ∀ i, i + 1 < levels m → k.r < k.a i → ∀ q : Y i, ∃ p : Y (i+1),
      ∀ l z, |R (i+1) p l z - R i q l z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (i+1))
    (i : ℕ) (hi : i + 1 < levels m) :
    ∀ q : (k.layer N s W R i).space, ∃ p : (k.layer N s W R (i+1)).space,
      ∀ l z, |(k.layer N s W R (i+1)).row p l z - (k.layer N s W R i).row q l z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (i+1) := by
  unfold layer
  by_cases ha : k.r < k.a i
  · rw [if_pos ha, if_pos (ha.trans_le (k.mono (Nat.le_succ i)))]
    exact move i hi ha
  · rw [if_neg ha]
    by_cases ha' : k.r < k.a (i+1)
    · rw [if_pos ha']
      exact fun q => q.property (i+1) (by omega) hi ha'
    · rw [if_neg ha']
      intro q
      refine ⟨⟨q.val,fun j hj => q.property j (by omega)⟩,fun l z => ?_⟩
      change |q.val l z - q.val l z| ≤ _
      rw [sub_self,abs_zero]
      exact mul_nonneg (inv_nonneg.mpr
        (by rw [show 100 * n ^ 4 = 2 * (50 * n ^ 4) by omega, pow_mul]
            exact pow_nonneg (sq_nonneg W) _)) (testRadius_pos _ _ _ _).le

set_option maxHeartbeats 600000 in
-- The parameter type changes with the pivot counts at the reversed index.
theorem hitP_bound (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (he : e < m)
    (hs : n ^ 100 ≤ s) (hW : (n : ℝ) ^ 1000 ≤ W) (hβ : 0 ≤ β) (hle : β ≤ m)
    (desc : ∀ i, i < levels m → k.r < k.a i → k.h i + e + 2 < m - e →
      Description (uniformRows (m - e) Ω) (R i) (k.h i + e + 2) n (levels m) 10 (e + 1))
    (move : ∀ i, i + 1 < levels m → k.r < k.a i → ∀ q : Y i, ∃ p : Y (i+1),
      ∀ l z, |R (i+1) p l z - R i q l z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (i+1)) :
    Grid.prob (k.HitP N s W R β) ≤ k.rateP e W β := by
  let L := levels m
  let S := k.layer N s W R
  refine le_trans ?_ (x_second_uniform (N := N) k (Y := fun i => (S (L-i)).space)
    (fun i => (S (L-i)).row) hn hm hmn he hs hW hβ hle ?_ ?_)
  · apply Grid.prob_mono
    rintro y ⟨F,hF,hy,hp⟩
    have hex : ∃ p : (S (L-L)).space, (S (L-L)).row p = F := by
      unfold S layer
      rw [Nat.sub_self]
      by_cases ha : k.r < k.a 0
      · rw [if_pos ha]
        exact hF.1 ha
      · rw [if_neg ha]
        exact ⟨⟨F,hF.2 (le_antisymm (le_of_not_gt ha) (k.lo 0))⟩,rfl⟩
    obtain ⟨p,hp'⟩ := hex
    refine ⟨p,?_,?_⟩
    · change ∀ j, |(S (L-L)).row p j (y j)| ≤ testRadius N s m (L-L)
      rw [hp', Nat.sub_self]
      exact hy
    · intro j i hi hiL
      have hi' : levels m - i < levels m := by omega
      have hq := hp _ hi' j
      rw [← mass_uniform] at hq
      dsimp only
      rw [hp', reversePsi, if_pos hi']
      exact hq
  · intro i hi hiL hd
    have hlt : L-i < levels m := by unfold L; omega
    have ha : k.r < k.a (L-i) := by
      by_contra! hah
      have heq : k.h (L-i) = k.H := by
        unfold h H
        rw [le_antisymm hah (k.lo _)]
      change k.h (L-i) + e + 2 < m - e at hd
      have hk : m ≤ k.H := k.large
      omega
    unfold S layer
    rw [if_pos ha]
    exact desc _ hlt ha hd
  · intro i hi hiL
    have hi' : L-(i+1)+1 < levels m := by unfold L; omega
    have h := k.layer_move N s W R move _ hi'
    rw [show L-(i+1)+1 = L-i by unfold L; omega] at h
    exact h

end XShape
end SmoothedSDP.Lattice
