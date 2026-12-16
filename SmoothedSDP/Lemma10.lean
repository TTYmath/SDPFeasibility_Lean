import SmoothedSDP.RationalRows
import SmoothedSDP.DomainPadding
import SmoothedSDP.Padding

/-!
# Appendix D, Lemma 10 (independent rows at several precisions)

The constant b simultaneously bounds the degree in the ordinary variables
and the powers in the three polynomial size bounds. Only positive-mass
row values need a rational representation or a transfer inequality.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset MvPolynomial Real

variable {Ω : Type} [Fintype Ω] {J L n b E : ℕ} {K : ℕ → Type}

/-- The deterministic hypotheses at one level. The extra unit in the
ordinary constraint count pays for a redundant enclosing ball. -/
def Description (w : Fin J → Ω → ℝ) {Y : Type} (R : Y → Fin J → Ω → ℝ)
    (d n L b E : ℕ) : Prop :=
  ∃ M N : ℕ, M ≤ n^b ∧ N + 1 ≤ J * (1 + L)^b ∧
    ∃ A : Domain Y d M N E (n^b) b,
    ∃ f g : Fin J → Ω → MvPolynomial (Fin d) ℝ,
      ∀ j z, 0 < w j z →
      degreeBound A.S (n^b) b (f j z) ∧ degreeBound A.S (n^b) b (g j z) ∧
      ∀ q, eval (A.coord q) (g j z) ≠ 0 ∧
        R q j z = eval (A.coord q) (f j z) / eval (A.coord q) (g j z)

/-- Explicit finite form of (61). Large dimensions are allowed at any
stage. The exponent uses natural subtraction, i.e. max(J − dᵢ, 0). -/
theorem lemma10 (w : Fin J → Ω → ℝ) (R : ∀ i, K i → Fin J → Ω → ℝ)
    (d : ℕ → ℕ) (ρ p : ℕ → ℝ) (W : ℝ)
    (hn : 2 ≤ n) (hb : 1 ≤ b) (hJ : 1 ≤ J) (hL : 1 ≤ L) (hLn : L ≤ n) (hW : 2 ≤ W)
    (hw : ∀ j z, 0 ≤ w j z) (htot : ∀ j, ∑ z, w j z = 1)
    (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i)
    (hdecay : ∀ i, 1 ≤ i → i + 1 ≤ L → ρ (i + 1) ≤ ρ i / 4)
    (h0 : p 0 = 1) (h1 : p 1 ≤ 1 / 2)
    (hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → p k ≤ p i)
    (hfloor : (W ^ (n ^ 3))⁻¹ ≤ p L)
    (hdesc : ∀ i, 1 ≤ i → i ≤ L → d i < J → Description w (R i) (d i) n L b E)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ q : K (i + 1), ∃ q' : K i,
      ∀ j z, 0 < w j z →
        |R i q' j z - R (i + 1) q j z| ≤ (W ^ (100 * n ^ 4))⁻¹ * ρ i) :
    mass (joint w) (finalEvent w R ρ p L) ≤
      (n : ℝ)^((2 * b + 6) * E * L) * exp ((21 + 5 * (b : ℝ)) * J * (L : ℝ)^2) *
      ∏ a ∈ range L, (p (a + 1) / p a) ^ (J - d (a + 1)) := by
  obtain ⟨r, hr, hfix⟩ := support_retraction w htot
  rw [mass_finalEvent_pad w hw R ρ p L r hfix]
  let R' := fun i (q : K i) (j : Fin J) (z : Ω) => R i q j (r j z)
  have hp (i : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L) := hmono i L hi hiL le_rfl
  have ht : ThresholdData R' ρ p (W ^ (100 * n ^ 4))⁻¹ L ⌈1 / p L⌉₊ := by
    refine threshold_data (by omega) hLn hW hfloor hp hρ hdecay ?_
    intro i hi hiL q
    obtain ⟨q', hq'⟩ := hmove i hi hiL q
    exact ⟨q', fun j z => hq' j _ (hr j z)⟩
  have hpos : 0 < p L := by
    have hW' : 0 < W := by linarith
    exact lt_of_lt_of_le (by positivity) hfloor
  let A : RowTests Ω :=
    { J := J
      L := L
      M := ⌈1 / p L⌉₊
      K := K
      d := d
      R := R'
      w := w
      ρ := ρ
      η := (W ^ (100 * n ^ 4))⁻¹
      p := p
      rows := hJ
      levels := hL
      nonneg := hw
      total := htot
      start := h0
      prob := fun i hi hiL => ⟨hpos.trans_le (hp i hi hiL),
        (hmono 1 i le_rfl hi hiL).trans h1⟩
      decreasing := by
        intro i hi
        cases i with
        | zero => rw [h0]; exact h1.trans (by norm_num)
        | succ i => exact hmono _ _ (Nat.succ_pos _) (Nat.le_succ _) hi
      thresholds := ht }
  let P := (1 + L)^b
  let N := J * P - 1
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hN : N + 1 ≤ J * P := (Nat.sub_add_cancel (Nat.mul_pos hJ hP)).le
  have hrat : A.RationalStages (n^b) N E (n^b) b := by
    intro i hi hiL hd
    obtain ⟨m, k, hm, hk, B, f, g, hfg⟩ := hdesc i hi hiL hd
    obtain ⟨B', hcoord, hS⟩ := B.pad hm (show k ≤ N from Nat.le_sub_of_add_le hk)
    refine ⟨B', fun j z => f j (r j z), fun j z => g j (r j z), ?_, ?_, ?_, ?_⟩
    · rw [hS]
      exact fun j z => (hfg j _ (hr j z)).1
    · rw [hS]
      exact fun j z => (hfg j _ (hr j z)).2.1
    · rw [hcoord]
      exact fun q j z => ((hfg j _ (hr j z)).2.2 q).1
    · rw [hcoord]
      exact fun q j z => ((hfg j _ (hr j z)).2.2 q).2
  exact A.rational_rows hn hb hrat (Nat.one_le_pow _ _ (by omega)) hb hP hN
    le_rfl le_rfl le_rfl le_rfl

end SmoothedSDP.Multi
