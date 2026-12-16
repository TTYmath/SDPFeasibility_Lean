import SmoothedSDP.Mixture
import SmoothedSDP.Candidates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Thresholds and residual transfer for independent rows

The stage space K i can be arbitrary. None of these arguments requires a
finite candidate list. All thresholds share the same auxiliary finite mesh.
In the manuscript's notation we set k = L, leaving stages with d_i ≥ J
in the recursion as well.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {J M L : ℕ} {Ω : Type} {K : ℕ → Type}

/-- Hypotheses used by the analytic tests at stages 1 through L. -/
structure ThresholdData (R : ∀ i, K i → Fin J → Ω → ℝ) (ρ p : ℕ → ℝ)
    (η : ℝ) (L M : ℕ) : Prop where
  radius : ∀ h, 1 ≤ h → h ≤ L → 0 < ρ h
  decay : ∀ h, 1 ≤ h → h + 1 ≤ L → ρ (h + 1) ≤ ρ h / 4
  error : 0 ≤ η
  mesh : 0 < M
  gap : 2 * L * η < 1 / (M : ℝ)
  price : ∀ h, 1 ≤ h → h ≤ L → 1 / ((M : ℝ) + 1) ≤ p h
  move : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ q : K (i + 1), ∃ q' : K i,
    ∀ j z, |R i q' j z - R (i + 1) q j z| ≤ η * ρ i

variable {R : ∀ i, K i → Fin J → Ω → ℝ} {ρ p : ℕ → ℝ} {η : ℝ}

/-- With L ≤ n, the explicit η and mesh size already give a strict gap. -/
theorem threshold_gap {n : ℕ} {W a : ℝ} (hn : 1 ≤ n) (hl : L ≤ n) (hw : 2 ≤ W)
    (ha : (W ^ (n ^ 3))⁻¹ ≤ a) :
    let m := ⌈1 / a⌉₊
    0 < m ∧ 2 * L * (W ^ (100 * n ^ 4))⁻¹ < 1 / (m : ℝ) ∧
      1 / ((m : ℝ) + 1) ≤ a := by
  let m := ⌈1 / a⌉₊
  have hw' : 1 ≤ W := by linarith
  have hw0 : 0 < W := by linarith
  have ha0 : 0 < a := (by positivity : 0 < (W ^ (n ^ 3))⁻¹).trans_le ha
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨hm, ?_, ?_⟩
  · have h₁ : 1 / a ≤ W ^ (n ^ 3) := by
      rw [one_div, inv_le_comm₀ ha0 (by positivity)]
      exact ha
    have h₂ : (m : ℝ) ≤ 2 * W ^ (n ^ 3) := by
      have hh : (m : ℝ) < 1 / a + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith [one_le_pow₀ (n := n ^ 3) hw']
    have h₃ : (L : ℝ) < W ^ n := by
      apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) hw n)
      exact_mod_cast hl.trans_lt (Nat.lt_two_pow_self (n := n))
    have hexp : 2 + n + n ^ 3 ≤ 100 * n ^ 4 := by
      have hn' := Nat.pow_le_pow_right hn (show 1 ≤ (4 : ℕ) by decide)
      rw [pow_one] at hn'
      have h3 := Nat.pow_le_pow_right hn (show 3 ≤ (4 : ℕ) by decide)
      omega
    have hbound : 2 * L * (m : ℝ) < W ^ (100 * n ^ 4) := by
      calc
        _ < 2 * W ^ n * (m : ℝ) := by gcongr
        _ ≤ 2 * W ^ n * (2 * W ^ (n ^ 3)) := by gcongr
        _ = (2:ℝ)^2 * W ^ n * W ^ (n ^ 3) := by ring
        _ ≤ W^2 * W^n * W ^ (n ^ 3) := by gcongr
        _ = W ^ (2 + n + n ^ 3) := by rw [pow_add, pow_add]
        _ ≤ _ := pow_le_pow_right₀ hw' hexp
    change 2 * L * (W ^ (100 * n ^ 4))⁻¹ < 1 / (m : ℝ)
    field_simp
    exact hbound
  · rw [div_le_iff₀ (by positivity), mul_comm]
    have h := (div_le_iff₀ ha0).mp (Nat.le_ceil (1 / a))
    change 1 ≤ ((m : ℝ) + 1) * a
    change 1 ≤ (m : ℝ) * a at h
    linarith

/-- Instantiate the mesh from the assumptions in the statement of Lemma 10. -/
theorem threshold_data {n : ℕ} {W : ℝ} (hn : 1 ≤ n) (hl : L ≤ n) (hw : 2 ≤ W)
    (ha : (W ^ (n ^ 3))⁻¹ ≤ p L)
    (hp : ∀ h, 1 ≤ h → h ≤ L → p L ≤ p h)
    (hr : ∀ h, 1 ≤ h → h ≤ L → 0 < ρ h)
    (hd : ∀ h, 1 ≤ h → h + 1 ≤ L → ρ (h + 1) ≤ ρ h / 4)
    (ht : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ q : K (i + 1), ∃ q' : K i,
      ∀ j z, |R i q' j z - R (i + 1) q j z| ≤ (W ^ (100 * n ^ 4))⁻¹ * ρ i) :
    ThresholdData R ρ p (W ^ (100 * n ^ 4))⁻¹ L ⌈1 / p L⌉₊ := by
  obtain ⟨hm, hg, hc⟩ := threshold_gap hn hl hw ha
  have hw0 : 0 < W := by linarith
  exact ⟨hr, hd, by positivity, hm, hg, fun i h h' => hc.trans (hp i h h'), ht⟩

theorem ThresholdData.radii (data : ThresholdData R ρ p η L M) {h i : ℕ}
    (hh : 1 ≤ h) (hi : h ≤ i) (hiL : i ≤ L) : ρ i ≤ ρ h := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hle ih =>
    have hd := data.decay i (hh.trans hle) hiL
    have hp := data.radius i (hh.trans hle) (by omega)
    have := ih (by omega)
    linarith

/-- The mesh point 2 + ℓ / M belongs to [2,3]. -/
def level (t : Fin (M + 1)) : ℝ := 2 + t.val / (M : ℝ)

theorem level_bounds (hM : 0 < M) (t : Fin (M + 1)) : 2 ≤ level t ∧ level t ≤ 3 := by
  have hl : (t.val : ℝ) / M ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ t.isLt)
  unfold level
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

/-- Width of the buffer at stage i. -/
def buffer (L i : ℕ) (η : ℝ) : ℝ := (L - i : ℕ) * η

theorem buffer_step (η : ℝ) {i : ℕ} (hi : i + 1 ≤ L) :
    buffer L i η = buffer L (i + 1) η + η := by
  unfold buffer
  rw [show L - i = L - (i+1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Weak upper and lower tests, with an overlap that includes equality. -/
def upper (R : ∀ i, K i → Fin J → Ω → ℝ) (ρ : ℕ → ℝ) (η : ℝ) {L M : ℕ}
    (i : ℕ) (q : K i) (h : ℕ) (z : Draw J M Ω) :=
  |R i q z.1 z.2.1| ≤ (level z.2.2 + buffer L i η) * ρ h

def lower (R : ∀ i, K i → Fin J → Ω → ℝ) (ρ : ℕ → ℝ) (η : ℝ) {L M : ℕ}
    (i : ℕ) (q : K i) (h : ℕ) (z : Draw J M Ω) :=
  (level z.2.2 - buffer L i η) * ρ h ≤ |R i q z.1 z.2.1|

theorem tight_upper (data : ThresholdData R ρ p η L M) {i h : ℕ} (hh : 1 ≤ h) (hl : h ≤ L)
    (q : K i) (z : Draw J M Ω)
    (ht : |R i q z.1 z.2.1| = (level z.2.2 - buffer L i η) * ρ h) :
    upper R ρ η (L := L) i q h z := by
  have hb : 0 ≤ buffer L i η := mul_nonneg (Nat.cast_nonneg _) data.error
  unfold upper
  rw [ht]
  exact mul_le_mul_of_nonneg_right (by linarith) (data.radius h hh hl).le

private theorem threshold_step (data : ThresholdData R ρ p η L M) {i : ℕ}
    (hi : 1 ≤ i) (hiL : i + 1 ≤ L) (q : K (i + 1)) :
    ∃ q' : K i,
      (∀ h, 1 ≤ h → h ≤ i + 1 → ∀ z : Draw J M Ω,
        upper R ρ η (L := L) (i + 1) q h z → upper R ρ η (L := L) i q' (min h i) z) ∧
      (∀ h, 1 ≤ h → h ≤ i → ∀ z : Draw J M Ω,
        lower R ρ η (L := L) (i + 1) q h z → lower R ρ η (L := L) i q' h z) := by
  obtain ⟨q', hq⟩ := data.move i hi hiL q
  have hbuf : 0 ≤ buffer L (i + 1) η := mul_nonneg (Nat.cast_nonneg _) data.error
  refine ⟨q', ?_, ?_⟩
  · intro h hh hhi z hz
    have hr := data.radii (le_min hh hi) (min_le_left h i) (hhi.trans hiL)
    have hi' := data.radii (le_min hh hi) (min_le_right h i) (by omega)
    have hd := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub
      (R i q' z.1 z.2.1) (R (i + 1) q z.1 z.2.1))
    have hle : 0 ≤ level z.2.2 + buffer L (i + 1) η := by
      linarith [(level_bounds data.mesh z.2.2).1]
    unfold upper at hz ⊢
    rw [buffer_step η hiL]
    linarith only [hd.trans (hq z.1 z.2.1), hz, mul_le_mul_of_nonneg_left hr hle,
      mul_le_mul_of_nonneg_left hi' data.error]
  · intro h hh hhi z hz
    have hr := data.radii hh hhi (by omega : i ≤ L)
    have hd := (neg_le_abs _).trans (abs_abs_sub_abs_le_abs_sub
      (R i q' z.1 z.2.1) (R (i + 1) q z.1 z.2.1))
    unfold lower at hz ⊢
    rw [buffer_step η hiL]
    linarith only [hd.trans (hq z.1 z.2.1), hz, mul_le_mul_of_nonneg_left hr data.error]

variable [Fintype Ω] {w : Fin J → Ω → ℝ}

private theorem mass_imp {X : Type} [Fintype X] {v : X → ℝ}
    (hv : ∀ z, 0 ≤ v z) {P Q : X → Prop} (h : ∀ z, P z → Q z) :
    mass v P ≤ mass v Q := by
  apply sum_le_sum
  intro z _
  by_cases hz : P z
  · rw [if_pos hz, if_pos (h z hz)]
  · rw [if_neg hz]
    split <;> simp [hv]

private theorem mass_neg {X : Type} [Fintype X] {v : X → ℝ}
    (hs : ∑ z, v z = 1) (P : X → Prop) :
    1 - mass v P = mass v (fun z => ¬P z) := by
  unfold mass
  rw [← hs, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by by_cases hz : P z <;> simp [hz]

/-- At a fixed candidate the overlap uses at most one mesh point per label and row. -/
theorem test_mass_le (data : ThresholdData R ρ p η L M)
    (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z) (hsum : ∀ j, ∑ z, w j z = 1)
    {h i : ℕ} (hh : 1 ≤ h) (hi : h ≤ i) (hiL : i ≤ L) (q : K i) :
    mass (mix w) (upper R ρ η (L := L) (M := M) i q h) ≤
      1 - mass (mix w) (lower R ρ η (L := L) (M := M) i q h) + p h := by
  let U := upper R ρ η (L := L) (M := M) i q h
  let D := lower R ρ η (L := L) (M := M) i q h
  have hgap : 2 * buffer L i η < 1 / (M : ℝ) := by
    rw [buffer, ← mul_assoc]
    apply lt_of_le_of_lt _ data.gap
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le L i) (by norm_num)) data.error
  have hr := data.radius h hh (hi.trans hiL)
  have hcoin : mass (mix w) (fun z => U z ∧ D z) ≤ 1 / ((M : ℝ) + 1) := by
    apply mass_mix_mesh w hJ hw hsum
    intro j z t t' ht ht'
    exact unique_mesh (r := |R i q j z| / ρ h) data.mesh hgap
      ⟨(le_div_iff₀ hr).mpr ht.2, (div_le_iff₀ hr).mpr ht.1⟩
      ⟨(le_div_iff₀ hr).mpr ht'.2, (div_le_iff₀ hr).mpr ht'.1⟩
  rw [mass_neg (mix_sum w hJ hsum)]
  apply le_trans _ (add_le_add le_rfl (hcoin.trans (data.price h hh (hi.trans hiL))))
  change mass (mix w) U ≤ mass (mix w) (fun z => ¬D z) + mass (mix w) (fun z => U z ∧ D z)
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hu : U z <;> by_cases hd : D z <;> simp [hu, hd, mix_nonneg w hw]

/-- Transfer the same candidate at every scale, including the final scale h = i+1. -/
theorem transfer_tests (data : ThresholdData R ρ p η L M) (hw : ∀ j z, 0 ≤ w j z)
    {i : ℕ} (hi : 1 ≤ i) (hiL : i + 1 ≤ L) (q : K (i + 1)) :
    ∃ q' : K i,
      (∀ h, 1 ≤ h → h ≤ i + 1 → ∀ z : Draw J M Ω,
        upper R ρ η (L := L) (i + 1) q h z → upper R ρ η (L := L) i q' (min h i) z) ∧
      (∀ h, 1 ≤ h → h ≤ i →
        mass (mix w) (lower R ρ η (L := L) (M := M) (i + 1) q h) ≤
        mass (mix w) (lower R ρ η (L := L) (M := M) i q' h)) := by
  obtain ⟨q', hu, hd⟩ := threshold_step data hi hiL q
  exact ⟨q', hu, fun h hh hhi => mass_imp (mix_nonneg w hw) (hd h hh hhi)⟩

/-- The event in the original product space. The witness is fixed for all
fresh-row probabilities. -/
def finalEvent (w : Fin J → Ω → ℝ) (R : ∀ i, K i → Fin J → Ω → ℝ)
    (ρ p : ℕ → ℝ) (L : ℕ) (x : Fin J → Ω) : Prop :=
  ∃ q : K L, (∀ j, |R L q j (x j)| ≤ ρ L) ∧
    ∀ j h, 1 ≤ h → h ≤ L → mass (w j) (fun z => |R L q j z| ≤ 4 * ρ h) ≤ p h

/-- Permuting the rows and adding arbitrary mesh points preserves the listed
upper tests. The fresh-row bound implies the required lower-test mass. -/
theorem final_tests (data : ThresholdData R ρ p η L M)
    (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z) (hsum : ∀ j, ∑ z, w j z = 1)
    (hL : 1 ≤ L) (x : Fin J → Ω) (σ : Equiv.Perm (Fin J)) (t : Fin J → Fin (M + 1))
    (hx : finalEvent w R ρ p L x) :
    ∃ q : K L, (∀ j, upper R ρ η (L := L) L q L (σ j, x (σ j), t j)) ∧
      ∀ h, 1 ≤ h → h ≤ L →
        1 - mass (mix w) (lower R ρ η (L := L) (M := M) L q h) ≤ p h := by
  obtain ⟨q, hobs, hfresh⟩ := hx
  refine ⟨q, ?_, ?_⟩
  · intro j
    apply (hobs (σ j)).trans
    apply le_mul_of_one_le_left (data.radius L hL le_rfl).le
    simp only [buffer, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (level_bounds data.mesh _).1
  · intro h hh hl
    rw [mass_neg (mix_sum w hJ hsum)]
    apply mass_mix_le w hJ hw
    intro j
    apply le_trans _ (hfresh j h hh hl)
    apply mass_imp (hw j)
    rintro z ⟨a, ha⟩
    simp only [lower, buffer, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, not_le] at ha
    exact ha.le.trans (mul_le_mul_of_nonneg_right
      ((level_bounds data.mesh a).2.trans (by norm_num)) (data.radius h hh hl).le)

end SmoothedSDP.Multi
