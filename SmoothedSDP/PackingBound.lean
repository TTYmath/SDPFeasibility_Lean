import SmoothedSDP.ShiftPacking
import SmoothedSDP.Profile

/-!
# The arithmetic profile bounds a grid probability

The event lies in an affine hyperplane with normal w, close to v. The
bound counts shifted copies of the entire event in a single larger grid.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {p H t k j : ℕ} {W r : ℝ} {v : Fin p → ℝ}

def digits (x : Fin p → Fin H) : Fin p → ℤ := fun i => (x i).val

/-- Count the shifts supplied by a candidate for the approximation profile. -/
theorem shift_lower (hW : 1 < W) (hp : 1 ≤ p) (hj : 1 ≤ j)
    {Q : Matrix (Fin j) (Fin p) ℤ} (hQ : Admissible Q v r)
    (ht : 2 * (p : ℝ) * W ^ (9 / 100 : ℝ) ≤ t)
    (hk : height Q * (t : ℝ) ^ j ≤ (p : ℝ) ^ j * k) :
    2 * W ^ (profile W v r + 6 / 100) ≤ (k : ℝ) := by
  have hW₀ := zero_lt_one.trans hW
  have hh := zero_lt_one.trans_le (one_le_height hQ.1)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hr : profile W v r + 6/100 ≤ logb W (height Q) + 9/100 * (j : ℝ) := by
    linarith only [profile_le hW hQ, hj']
  have he := rpow_le_rpow_of_exponent_le hW.le hr
  rw [rpow_add hW₀ (logb W (height Q)), rpow_logb hW₀ hW.ne' hh, rpow_mul_natCast hW₀.le] at he
  have ht' := pow_le_pow_left₀ (by positivity) ht j
  rw [mul_pow, mul_pow] at ht'
  have h₂ : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p : ℝ) ^ j)
  calc
    _ ≤ (p : ℝ) ^ j * (2 ^ j * (height Q * (W ^ (9/100 : ℝ))^j)) := by gcongr
    _ = height Q * (2^j * (p : ℝ) ^ j * (W ^ (9/100 : ℝ))^j) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht' hh.le).trans hk

/-- Integer translates of an event on an affine hyperplane. -/
theorem affine_packing (P : (Fin p → Fin H) → Prop)
    (hH : 1 ≤ H) (hp : 1 ≤ p) (hW : 1 < W)
    (hsize : 4 * p * ((p + 1) * (t + 1)) ≤ H)
    (ht : 2 * (p : ℝ) * W ^ (9 / 100 : ℝ) ≤ t)
    (w : Fin p → ℝ) (hw : w ≠ 0) (happrox : (∑ i, (v i - w i) ^ 2) ≤ r ^ 2)
    (ha : ∀ x y, P x → P y → realVec (digits x - digits y) ⬝ᵥ w = 0) :
    Grid.prob P ≤ W ^ (-profile W v r - 6/100) := by
  let V : Submodule ℝ (Fin p → ℝ) :=
    { carrier := {x | x ⬝ᵥ w = 0}
      zero_mem' := zero_dotProduct _
      add_mem' := fun {_ _} h h' => (add_dotProduct _ _ _).trans (by rw [h, h', zero_add])
      smul_mem' := fun a _ h => (smul_dotProduct a _ _).trans (by rw [h, smul_zero]) }
  obtain ⟨L, hL, hr, hc, hs⟩ :=
    cover_separate V (by positivity : 0 ≤ 2 * ((t : ℝ) + 1))
  obtain ⟨j, Q, hQ, hker⟩ := primitive_quotient L hr
  have hj : 1 ≤ j := by
    by_contra! h
    have hj : j = 0 := by omega
    subst j
    apply hw
    funext i
    have hz : Pi.single i (1 : ℝ) ⬝ᵥ w = 0 :=
      hL ((hker _).mp (funext fun a => Fin.elim0 a))
    simpa using hz
  have hadm : Admissible Q v r :=
    ⟨hQ, w, happrox, fun x hx => hL ((hker x).mp hx)⟩
  obtain ⟨k, s, hk, hb, hi⟩ := many_shifts V L hc hs Q hQ hker
  have hlow := shift_lower hW hp hj hadm ht hk
  have hcount : Nat.card {x // P x} * k ≤ 2 * H ^ p := by
    refine le_trans (packing_card P s hb ?_) (Grid.enlargement_factor hH hsize)
    intro x y hx hy a b heq
    have hxy : s a - s b = digits y - digits x := by
      ext i
      simp only [Pi.sub_apply, digits]
      linarith [heq i]
    exact hi a b (by rw [hxy]; exact ha y x hy hx)
  have hW₀ := zero_lt_one.trans hW
  rw [show -profile W v r - 6/100 = -(profile W v r + 6/100) by ring,
    rpow_neg hW₀.le, Grid.prob, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hu : (Nat.card {x // P x} : ℝ) * k ≤ 2 * (H : ℝ)^p := by exact_mod_cast hcount
  linarith only [hu, mul_le_mul_of_nonneg_left hlow
    (Nat.cast_nonneg (α := ℝ) (Nat.card {x // P x}))]

end SmoothedSDP.Lattice
