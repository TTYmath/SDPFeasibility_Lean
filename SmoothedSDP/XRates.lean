import SmoothedSDP.XRecord
import SmoothedSDP.Rates
import SmoothedSDP.Uniform

/-!
# The two probability exponents in the vector case

The two row spaces are conditioned differently. We prove separate
uniform bounds for them, then combine the complementary savings.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Scales Multi Savings

variable {n m N s e : ℕ} {β W : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Y : ℕ → Type}

namespace XShape
variable (k : XShape n m)

theorem h_anti : Antitone k.h := by
  intro i j hij
  apply Fintype.card_le_of_injective
    (fun p : Trail n (k.a j) => (⟨p.val,(k.mono hij).trans p.property.1,
      p.property.2⟩ : Trail n (k.a i)))
  intro x y h
  have ha := congrArg Subtype.val h
  exact Subtype.ext ha

theorem h_le (i : ℕ) : k.h i ≤ k.H := by
  apply Fintype.card_le_of_injective
    (fun p : Trail n (k.a i) => (⟨p.val,(k.lo i).trans p.property.1,
      p.property.2⟩ : Trail n k.r))
  intro x y h
  have ha := congrArg Subtype.val h
  exact Subtype.ext ha

def sV (e : ℕ) (β : ℝ) :=
  forward (levels m) (phi β (depth m)) (fun i => k.h i - e - 1)

def sP (e : ℕ) (β : ℝ) :=
  backward (levels m) (reversePsi m β) (fun i => m - k.h i - 2 * e - 2)

def rateV (e : ℕ) (W β : ℝ) :=
  overhead n 10 (e + 1) k.H (levels m) * W ^ (-k.sV e β)

def rateP (e : ℕ) (W β : ℝ) :=
  overhead n 10 (e + 1) (m-e) (levels m) * W ^ (-k.sP e β)

end XShape

theorem phi_mono (m : ℕ) (hβ : 0 ≤ β) : Monotone (phi β (depth m)) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [phi, phi, if_neg (Nat.succ_ne_zero i)]
  split
  · have hr := root8_nonneg (point_bounds (depth m) (i+1)).1
    positivity
  have h : point (depth m) i ≤ point (depth m) (i+1) := by
    by_cases hi : i < 2 * depth m + 3
    · exact sub_nonneg.mp ((left_bounds _).1.le.trans (point_gap hi))
    · simp [point, show i ≠ 0 by omega, show ¬i ≤ depth m + 1 by omega,
        show ¬i ≤ 2 * depth m + 2 by omega, show ¬i+1 ≤ depth m + 1 by omega,
        show ¬i+1 ≤ 2 * depth m + 2 by omega]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (point_bounds _ _).1 h (by norm_num)) hβ) _

theorem phi_end (m : ℕ) (β : ℝ) : phi β (depth m) (levels m) ≤ β + 1 := by
  rw [levels, phi, if_neg (by omega), point_last, root8, one_rpow, mul_one]
  linarith

theorem XShape.savings (k : XShape n m) (e : ℕ) (hm : 2 ≤ m) (hβ : 0 ≤ β) (hle : β ≤ m) :
    (m : ℝ) * (β + 3 / 100) - (3 * (e : ℝ) + 3) * (β + 1) ≤ k.sV e β + k.sP e β := by
  refine x_bound k.h_anti (phi_mono m hβ) (reversePsi_antitone m hβ) (by simp [phi])
    (reversePsi_last m β) ?_ (phi_end m β) (reversePsi_bounds hβ (levels_pos m)).2
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · rw [reversePsi_last, add_zero]
    exact pay_last β _
  · rw [reversePsi, if_pos hi]
    exact (pay_and_extrapay (by exact_mod_cast hm : (2 : ℝ) ≤ m) hβ hle hi).1

private theorem phi_first (m : ℕ) (hn : 3 ≤ n) (hW : (n : ℝ) ^ 1000 ≤ W)
    (hβ : 0 ≤ β) : W ^ (-phi β (depth m) 1) ≤ 1 / 2 := by
  have hw₁ := one_le_two.trans (reverse_base hn hW)
  rw [rpow_neg (zero_le_one.trans hw₁), one_div]
  apply inv_anti₀ (by norm_num)
  have he : 4 / 100 ≤ phi β (depth m) 1 := by
    rw [phi, if_neg (by decide)]
    exact le_add_of_nonneg_left (mul_nonneg hβ (root8_nonneg (point_bounds _ _).1))
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  calc
    2 ≤ (n : ℝ) := hn₂
    _ ≤ ((n : ℝ) ^ 1000) ^ (4 / 100 : ℝ) := by
      rw [← rpow_natCast_mul (Nat.cast_nonneg _)]
      exact self_le_rpow_of_one_le (one_le_two.trans hn₂) (by norm_num)
    _ ≤ W ^ (4 / 100 : ℝ) := rpow_le_rpow (by positivity) hW (by norm_num)
    _ ≤ _ := rpow_le_rpow_of_exponent_le hw₁ he

theorem first_decay (N : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (i : ℕ) (_hi : 1 ≤ i) (hiL : i + 1 ≤ levels m) :
    xFirstRadius N s m (i+1) ≤ xFirstRadius N s m i / 4 := by
  have hgap := stageNat_gap hn hm hmn hs (i := i) hiL
  have hl : 20 ≤ n ^ 10 := (by decide : 20 ≤ 3 ^ 10).trans (Nat.pow_le_pow_left hn 10)
  have hR : 4 ≤ precisionBase N := le_trans (by norm_num) (xBase_ge N)
  unfold xFirstRadius
  rw [div_eq_mul_inv, ← _root_.mul_inv]
  apply inv_anti₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ (precisionBase_gt_one N).le (by omega)

set_option maxHeartbeats 700000 in
-- The dependent index k.H needs extra reductions when bundling the first test.
theorem x_first_uniform (k : XShape n m) (R : ∀ i, Y i → Fin k.H → Ω → ℝ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (hW : (n : ℝ) ^ 1000 ≤ W) (hβ : 0 ≤ β) (hle : β ≤ m)
    (hdesc : ∀ i, 1 ≤ i → i ≤ levels m → k.dV e i < k.H →
      Description (uniformRows k.H Ω) (R i) (k.dV e i) n (levels m) 10 (e + 1))
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ levels m → ∀ q : Y (i + 1), ∃ q' : Y i,
      ∀ j z, |R i q' j z - R (i + 1) q j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * xFirstRadius N s m i) :
    Grid.prob (finalEvent (uniformRows k.H Ω) R (xFirstRadius N s m)
      (fun i => W ^ (-phi β (depth m) i)) (levels m)) ≤ k.rateV e W β := by
  have hm₂ : 2 ≤ m := by omega
  have hr := precisionBase_gt_one N
  have hl : (m : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
    have hh : m + 1 ≤ n ^ 3 := by
      rw [pow_succ]
      nlinarith only [hmn, Nat.mul_le_mul_left (n ^ 2) hn,
        Nat.le_self_pow (by decide : 2 ≠ 0) n, hn]
    exact_mod_cast hh
  let T : Test Ω k.H (levels m) n 10 (e + 1) W :=
    { K := Y, w := uniformRows k.H Ω, R := R, d := k.dV e
      ρ := xFirstRadius N s m, α := phi β (depth m)
      rows := le_trans (by omega : 1 ≤ m) k.large
      levels := levels_pos m, scale := levels_le_dim hm hmn
      size := by omega
      degree := by decide
      base := reverse_base hn hW
      nonneg := uniformRows_nonneg, total := uniformRows_total Ω
      radius := fun _ _ _ => inv_pos.mpr (pow_pos (zero_lt_one.trans hr) _)
      decay := first_decay N hn hm₂ hmn hs
      start := by simp [phi]
      first := phi_first m hn hW hβ
      increasing := fun _ _ _ hij _ => phi_mono m hβ hij
      terminal := (phi_end m β).trans ((add_le_add_left hle _).trans hl)
      describe := hdesc
      move := fun i hi hi' q => by
        obtain ⟨p,hp⟩ := hmove i hi hi' q
        exact ⟨p,fun j z _ => hp j z⟩ }
  have heq : T.saving = k.sV e β := by
    unfold Test.saving XShape.sV forward
    apply sum_congr rfl
    intro i _
    have hd : k.H - T.d (i+1) = k.h i - e - 1 := by
      change k.H - k.dV e (i+1) = _
      simp only [XShape.dV,Nat.add_sub_cancel]
      have := k.h_le i
      omega
    dsimp only
    rw [hd]
  rw [← mass_joint_uniform]
  exact T.bound.trans_eq (by rw [heq]; rfl)

end SmoothedSDP.Lattice
