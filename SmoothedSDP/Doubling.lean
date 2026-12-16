import SmoothedSDP.Main

/-!
# A schedule that only uses realized data

Run one step of the exact test and one step of a sequence of increasingly
accurate sign tests per round. Each approximation stage has one additional
tick in the abstract time model. Bounds using the unknown original size
apply to the analysis only.
-/
noncomputable section
namespace SmoothedSDP.Schedule
open Finset

def delta (j : ℕ) : ℝ := ((2 : ℝ) ^ (2 ^ j : ℕ))⁻¹
def through (time : ℕ → ℕ) (j : ℕ) := ∑ k ∈ range (j+1), (time k + 1)

def Ready (est : ℕ → ℝ) (time : ℕ → ℕ) (E r : ℕ) : Prop :=
  E ≤ r ∨ ∃ j, through time j ≤ r ∧ delta j < |est j|

private theorem done (est : ℕ → ℝ) (time : ℕ → ℕ) (E : ℕ) : ∃ r, Ready est time E r :=
  ⟨E,Or.inl le_rfl⟩

open Classical in
def rounds (est : ℕ → ℝ) (time : ℕ → ℕ) (E : ℕ) := Nat.find (done est time E)

open Classical in
theorem ready (est : ℕ → ℝ) (time : ℕ → ℕ) (E : ℕ) :
    Ready est time E (rounds est time E) := Nat.find_spec (done est time E)

open Classical in
theorem rounds_le_exact (est : ℕ → ℝ) (time : ℕ → ℕ) (E : ℕ) :
    rounds est time E ≤ E := Nat.find_min' (done est time E) (Or.inl le_rfl)

open Classical in
theorem rounds_le_stage {est : ℕ → ℝ} (time : ℕ → ℕ) (E : ℕ) {j : ℕ}
    (hj : delta j < |est j|) : rounds est time E ≤ through time j :=
  Nat.find_min' (done est time E) (Or.inr ⟨j,le_rfl,hj⟩)

theorem stage_number (time : ℕ → ℕ) (j : ℕ) : j + 1 ≤ through time j := by
  simpa only [through, sum_const, card_range, smul_eq_mul, mul_one] using
    (sum_le_sum (s := range (j+1)) (f := fun _ => (1 : ℕ)) (g := fun k => time k + 1)
      (fun _ _ => by omega))

/-- If the two tests finish together we use the exact answer. -/
def answer (dual : Bool) (est : ℕ → ℝ) (time : ℕ → ℕ) (E : ℕ) (exactAnswer : Prop) :=
  let r := rounds est time E
  if E ≤ r then exactAnswer else
    ∃ j ≤ r, through time j ≤ r ∧ delta j < |est j| ∧
      (if dual then 0 < est j else est j < 0)

theorem answer_correct {dual : Bool} {est : ℕ → ℝ} {time : ℕ → ℕ} {E : ℕ}
    {exactAnswer P : Prop} (h : exactAnswer ↔ P)
    (hs : ∀ j, decision dual (est j) (2 * delta j) exactAnswer ↔ P) :
    answer dual est time E exactAnswer ↔ P := by
  have hc (j) (hj : delta j < |est j|) :
      (if dual then 0 < est j else est j < 0) ↔ P := by
    simpa only [decision, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      if_neg hj.not_ge] using hs j
  unfold answer
  dsimp only
  split
  · exact h
  · rename_i hlate
    constructor
    · rintro ⟨j,_,_,hj,hval⟩
      exact (hc j hj).mp hval
    · intro hp
      obtain ⟨j,ht,hj⟩ := (ready est time E).resolve_left hlate
      exact ⟨j, (Nat.le_succ _).trans ((stage_number _ _).trans ht), ht, hj, (hc j hj).mpr hp⟩

/-- A suitable stage exists and requests less than twice the target
number of bits. Neither the clock nor the answer uses this index. -/
theorem doubling_stage (q : ℕ) (hq : 1 ≤ q) :
    ∃ j : ℕ, q ≤ 2 ^ j ∧ 2 ^ j < 2 * q := by
  have hex : ∃ j : ℕ, q ≤ 2 ^ j := ⟨q,Nat.lt_two_pow_self.le⟩
  let j := Nat.find hex
  refine ⟨j,Nat.find_spec hex,?_⟩
  by_cases hz : j = 0
  · rw [hz,pow_zero]
    omega
  have hm : ¬q ≤ 2 ^ (j-1) := Nat.find_min hex (show j-1 < j by omega)
  rw [show 2 ^ j = 2 ^ (j-1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  omega

set_option exponentiation.threshold 280 in
theorem precision_stage {n N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) :
    ∃ j : ℕ, delta j ≤ precision n N / 2 ∧ 2 ^ j ≤ (2 * N) ^ 266 := by
  let q := 1 + (N + 2) ^ 100 * (100 * n ^ 160)
  obtain ⟨j,hj,hj'⟩ := doubling_stage q (by unfold q; omega)
  refine ⟨j,?_,hj'.le.trans ?_⟩
  · have hh : 2 / precision n N ≤ (2 : ℝ) ^ (2 ^ j : ℕ) := by
      rw [precision_bits]
      exact pow_le_pow_right₀ (by norm_num) hj
    have hx := inv_anti₀ (div_pos (by norm_num) (precision_pos n N)) hh
    rwa [inv_div] at hx
  · have ht : 100 ≤ (2 * N)^4 :=
      (by decide : 100 ≤ 4^4).trans (Nat.pow_le_pow_left (by omega) _)
    have hq : (N+2)^100 * (100 * n^160) ≤ (2 * N)^264 := by
      calc
        _ ≤ (2 * N)^100 * ((2 * N)^4 * (2 * N)^160) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
            (Nat.mul_le_mul ht (Nat.pow_le_pow_left (by omega) _))
        _ = _ := by rw [← pow_add, ← pow_add]
    have hp : 1 ≤ (2 * N)^264 :=
      one_le_pow₀ (show 1 ≤ 2 * N from Nat.mul_pos (by decide) (by omega))
    have h4 : 4 ≤ (2 * N)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
    have twice {a b : ℕ} (h : a ≤ b) (hb : 1 ≤ b) : 2 * (1+a) ≤ b * 4 := by omega
    calc
      2 * q ≤ (2 * N)^264 * 4 := twice hq hp
      _ ≤ (2 * N)^264 * (2 * N)^2 := Nat.mul_le_mul_left _ h4
      _ = _ := (pow_add _ _ _).symm

end SmoothedSDP.Schedule
