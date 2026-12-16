import SmoothedSDP.WindowCorrection
import SmoothedSDP.HeightLayer
import SmoothedSDP.LabelCount

/-!
# A cardinality and height inequality for a short interval

For an e-row lattice basis Q, consider a set of integer differences S
admitting real lifts under Q in the coordinate box of radius two.
The annihilator of S gives a rational subspace of the original space.
Multiplication by its height offsets the number of differences.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Submodule
variable {e p : ℕ} {Q : Matrix (Fin e) (Fin p) ℤ}

def SmallLift (Q : Matrix (Fin e) (Fin p) ℤ) (z : Fin e → ℤ) (r : ℝ) : Prop :=
  ∃ y : Fin p → ℝ, toReal Q *ᵥ y = realVec z ∧ ∀ i, |y i| ≤ r

theorem restriction_count (hQ : Function.Surjective Q.mulVec)
    (S : Finset (Fin e → ℤ)) (hS : 1 < S.card) (hl : ∀ z ∈ S, SmallLift Q z 2) :
    ∃ (j h : ℕ) (A : Matrix (Fin j) (Fin e) ℤ), j + h = e ∧ 1 ≤ h ∧
      Function.Surjective A.mulVec ∧
      (∀ x, toReal A *ᵥ x = 0 ↔ x ∈ span ℝ (realVec '' (↑S : Set (Fin e → ℤ)))) ∧
      height (A * Q) * S.card ≤ height Q * (6 * (p : ℝ)) ^ h := by
  let V := span ℝ (realVec '' (↑S : Set (Fin e → ℤ)))
  have hv : RationalSpan V := ⟨S,rfl⟩
  obtain ⟨h,C,hC,hfin,hc,_⟩ := rational_space V hv
  have hV : V = realRowSpace C := Submodule.ext hc
  obtain ⟨j,A,hA,hker⟩ := primitive_quotient V hv
  have hk : ∀ x, toReal A *ᵥ x = 0 ↔ x ∈ realRowSpace C := by rw [← hV]; exact hker
  have hj := (dual_completion hC hA hk).1
  obtain ⟨Z,hZ,_,hcard,_⟩ :=
    label_count_lift C hC S (card_pos.mp (by omega)) hV
  have hh : 1 ≤ h := by
    by_contra! hzero
    have : h = 0 := by omega
    clear hfin
    subst h
    have : (S.card : ℝ) ≤ 1 := by simpa using hcard
    exact (not_le.mpr hS) (by exact_mod_cast this)
  choose y hy hy' using (fun i => hl _ (hZ i))
  let Y : Matrix (Fin p) (Fin h) ℝ := Matrix.of fun a i => y i a
  have he : toReal Q * Y = (toReal C)ᵀ * toReal Z := by
    ext i k
    exact congrFun ((hy k).trans (realVec_mul Cᵀ (Z.col k)).symm) i
  have hdet := height_layer_sharp hQ hC hA hk he (fun i k => hy' k i)
  have h₀ := zero_le_one.trans (one_le_height (int_mul_surjective hA hQ))
  refine ⟨j,h,A,hj,hh,hA,hker,?_⟩
  calc
    _ ≤ height (A * Q) * (3 ^ h * |(Z.det : ℝ)|) := mul_le_mul_of_nonneg_left hcard h₀
    _ = 3 ^ h * (height (A * Q) * |(Z.det : ℝ)|) := by ring
    _ ≤ 3 ^ h * (height Q * (2 * (p : ℝ)) ^ h) :=
      mul_le_mul_of_nonneg_left hdet (by positivity)
    _ = _ := by rw [mul_left_comm, ← mul_pow, ← mul_assoc]; norm_num

theorem SmallLift.sub {a b : Fin e → ℤ} (ha : SmallLift Q a 1) (hb : SmallLift Q b 1) :
    SmallLift Q (a - b) 2 := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  refine ⟨x - y, by rw [mulVec_sub, hx, hy, realVec_sub], ?_⟩
  intro i
  exact (abs_sub _ _).trans (by linarith only [hx' i,hy' i])

theorem SmallLift.entry {z : Fin e → ℤ} (hz : SmallLift Q z 2)
    {T : ℝ} (hb : ∀ i k, |(Q i k : ℝ)| ≤ T) (i : Fin e) :
    |(z i : ℝ)| ≤ 2 * p * T := by
  obtain ⟨y,hy,hy'⟩ := hz
  change |realVec z i| ≤ _
  rw [← hy, mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin p, T * 2 := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hb i k) (hy' k) (abs_nonneg _) ((abs_nonneg _).trans (hb i k))
    _ = _ := by simp; ring

end SmoothedSDP.Lattice
