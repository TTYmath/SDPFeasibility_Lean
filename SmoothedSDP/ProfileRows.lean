import SmoothedSDP.Lemma9
import SmoothedSDP.Uniform

/-!
# Translated integer rows at several profile precisions

Lemma 9 supplies every fresh-row estimate needed by Lemma 10. The final
direction and row offsets may depend on the observations through the
chosen parameter. A separate variant permits comparison with a nearby
direction at each precision.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {J L n N b E H p : ℕ} {K : ℕ → Type}

/-- A translated integer row evaluated in ordinary coefficient coordinates. -/
def profileRowResidual (H : ℕ) (q : Fin J → Fin p → ℝ)
    (v : ∀ i, K i → Fin p → ℝ) (f : ∀ i, K i → Fin J → ℝ)
    (i : ℕ) (θ : K i) (j : Fin J) (z : Fin p → Fin H) : ℝ :=
  (∑ k, (q j k + (z k).val) * v i θ k) - f i θ j

/-- Use the comparison direction only on the random digits. The
deterministic shift can be absorbed into the target without any bound
on the translation. -/
theorem approx_profile_interval (v a q : Fin p → ℝ) (c : ℝ)
    {W ρ : ℝ} {s : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hW : (n : ℝ) ^ 200 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hs : 2 ≤ s) (ha : 1 ≤ ∑ i, (a i) ^ 2)
    (hclose : 4 * ρ + (H : ℝ) * (∑ k, |a k - v k|) ≤ (Lattice.precisionBase N ^ s)⁻¹)
    (j : Fin J) :
    mass (uniformRows J (Fin p → Fin H) j)
      (fun z => |(∑ k, (q k + (z k).val) * v k) - c| ≤ 4 * ρ) ≤
    W ^ (-Lattice.profile W a ((Lattice.precisionBase N ^ (s - 1))⁻¹) - 6 / 100) := by
  unfold uniformRows
  rw [mass_uniform]
  refine (Grid.prob_mono ?_).trans (Lattice.lemma9 a 0 (c - ∑ k, q k * v k)
    hn hnN hp hW hWN hH hH' hs ha)
  intro z hz
  have herr : |∑ k, ((z k).val : ℝ) * (a k - v k)| ≤ (H : ℝ) * ∑ k, |a k - v k| := by
    rw [Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (z k).isLt.le) (abs_nonneg _)
  have heq :
      (∑ k, ((0 : Fin p → ℝ) k + (z k).val) * a k) - (c - ∑ k, q k * v k) =
      ((∑ k, (q k + (z k).val) * v k) - c) + ∑ k, ((z k).val : ℝ) * (a k - v k) := by
    simp only [Pi.zero_apply, zero_add, add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hz herr).trans hclose)

/-- Multiscale row bound with one comparison direction per precision.
The observed residuals are tested in the final parameter's direction. -/
theorem approx_profile_integer_rows (q : Fin J → Fin p → ℝ)
    (v : ∀ i, K i → Fin p → ℝ) (f : ∀ i, K i → Fin J → ℝ)
    (d s : ℕ → ℕ) (ρ P : ℕ → ℝ) (W : ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hb : 1 ≤ b) (hJ : 1 ≤ J) (hL : 1 ≤ L) (hLn : L ≤ n)
    (hW : (n : ℝ) ^ 200 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i)
    (hdecay : ∀ i, 1 ≤ i → i + 1 ≤ L → ρ (i + 1) ≤ ρ i / 4)
    (h0 : P 0 = 1) (h1 : P 1 ≤ 1 / 2)
    (hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → P k ≤ P i)
    (hfloor : (W ^ (n ^ 3))⁻¹ ≤ P L)
    (hs : ∀ h, 1 ≤ h → h ≤ L → 2 ≤ s h)
    (hdesc : ∀ i, 1 ≤ i → i ≤ L → d i < J →
      Description (uniformRows J (Fin p → Fin H)) (profileRowResidual H q v f i) (d i) n L b E)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ θ : K (i + 1), ∃ θ' : K i, ∀ j z,
      |profileRowResidual H q v f i θ' j z - profileRowResidual H q v f (i + 1) θ j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * ρ i) :
    Grid.prob (fun x : Fin J → Fin p → Fin H => ∃ θ : K L,
      (∀ j, |(∑ k, (q j k + (x j k).val) * v L θ k) - f L θ j| ≤ ρ L) ∧
      ∀ h, 1 ≤ h → h ≤ L → ∃ a : Fin p → ℝ,
        1 ≤ (∑ k, (a k) ^ 2) ∧
        4 * ρ h + (H : ℝ) * (∑ k, |a k - v L θ k|) ≤ (Lattice.precisionBase N ^ s h)⁻¹ ∧
        W ^ (-Lattice.profile W a ((Lattice.precisionBase N ^ (s h - 1))⁻¹) - 6 / 100) ≤ P h) ≤
      (n : ℝ) ^ ((2 * b + 6) * E * L) * Real.exp ((21 + 5 * (b : ℝ)) * J * (L : ℝ) ^ 2) *
      ∏ i ∈ range L, (P (i + 1) / P i) ^ (J - d (i + 1)) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂]
  have hW₂ : 2 ≤ W := by
    apply hn₂.trans
    apply le_trans _ hW
    simpa only [pow_one] using pow_le_pow_right₀ hn₁ (by decide : 1 ≤ 200)
  have hH₀ : 0 < (H : ℝ) := (Real.rpow_pos_of_pos (by linarith only [hW₂]) _).trans_le hH
  haveI : NeZero H := ⟨(show 0 < H by exact_mod_cast hH₀).ne'⟩
  have htransfer (i) (hi : 1 ≤ i) (hl : i + 1 ≤ L) (θ : K (i + 1)) :
      ∃ θ' : K i, ∀ j z, 0 < uniformRows J (Fin p → Fin H) j z →
      |profileRowResidual H q v f i θ' j z - profileRowResidual H q v f (i + 1) θ j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * ρ i := by
    obtain ⟨θ', ht⟩ := hmove i hi hl θ
    exact ⟨θ', fun j z _ => ht j z⟩
  have hbound := lemma10 (uniformRows J (Fin p → Fin H)) (profileRowResidual H q v f) d ρ P W
    hn hb hJ hL hLn hW₂ uniformRows_nonneg (uniformRows_total _) hρ hdecay h0 h1 hmono
    hfloor hdesc htransfer
  rw [mass_joint_uniform] at hbound
  refine (Grid.prob_mono ?_).trans hbound
  rintro x ⟨θ, hx, hprofile⟩
  refine ⟨θ, hx, ?_⟩
  intro j h hh hl
  obtain ⟨a, ha, hclose, haP⟩ := hprofile h hh hl
  exact (approx_profile_interval (v L θ) a (q j) (f L θ j) hn hnN hp hW hWN hH hH'
    (hs h hh hl) ha hclose j).trans haP

/-- Multiscale bound for observed integer rows. The profile inequalities
are part of the existential event. All fresh-row bounds follow from
Lemma 9 with the given mesh precisions. -/
theorem profile_integer_rows (q : Fin J → Fin p → ℝ)
    (v : ∀ i, K i → Fin p → ℝ) (f : ∀ i, K i → Fin J → ℝ)
    (d s : ℕ → ℕ) (ρ P : ℕ → ℝ) (W : ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hb : 1 ≤ b) (hJ : 1 ≤ J) (hL : 1 ≤ L) (hLn : L ≤ n)
    (hW : (n : ℝ) ^ 200 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i)
    (hdecay : ∀ i, 1 ≤ i → i + 1 ≤ L → ρ (i + 1) ≤ ρ i / 4)
    (h0 : P 0 = 1) (h1 : P 1 ≤ 1 / 2)
    (hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → P k ≤ P i)
    (hfloor : (W ^ (n ^ 3))⁻¹ ≤ P L)
    (hs : ∀ h, 1 ≤ h → h ≤ L → 2 ≤ s h)
    (hsmall : ∀ h, 1 ≤ h → h ≤ L → 4 * ρ h ≤ (Lattice.precisionBase N ^ s h)⁻¹)
    (hdesc : ∀ i, 1 ≤ i → i ≤ L → d i < J →
      Description (uniformRows J (Fin p → Fin H)) (profileRowResidual H q v f i) (d i) n L b E)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ θ : K (i + 1), ∃ θ' : K i, ∀ j z,
      |profileRowResidual H q v f i θ' j z - profileRowResidual H q v f (i + 1) θ j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * ρ i) :
    Grid.prob (fun x : Fin J → Fin p → Fin H => ∃ θ : K L,
      (∀ j, |(∑ k, (q j k + (x j k).val) * v L θ k) - f L θ j| ≤ ρ L) ∧
      1 ≤ (∑ k, (v L θ k) ^ 2) ∧
      ∀ h, 1 ≤ h → h ≤ L →
        W ^ (-Lattice.profile W (v L θ) ((Lattice.precisionBase N ^ (s h - 1))⁻¹) - 6 / 100)
          ≤ P h) ≤
      (n : ℝ) ^ ((2 * b + 6) * E * L) * Real.exp ((21 + 5 * (b : ℝ)) * J * (L : ℝ) ^ 2) *
      ∏ i ∈ range L, (P (i + 1) / P i) ^ (J - d (i + 1)) := by
  refine (Grid.prob_mono ?_).trans
    (approx_profile_integer_rows q v f d s ρ P W hn hnN hp hb hJ hL hLn hW hWN hH hH'
      hρ hdecay h0 h1 hmono hfloor hs hdesc hmove)
  rintro x ⟨θ, hx, hv, hprofile⟩
  refine ⟨θ, hx, fun h hh hl => ⟨v L θ, hv, ?_, hprofile h hh hl⟩⟩
  simpa using hsmall h hh hl

end SmoothedSDP.Multi
