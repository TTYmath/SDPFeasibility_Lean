import SmoothedSDP.LabelWindow
import SmoothedSDP.LabelBox
import SmoothedSDP.RefinementCost

/-!
# List sizes at the successive pivot precisions

A code uses integral columns of a short basis and a maximal minor K.
The finite set attached to K contains every such column and its
definition is independent of the continuous coordinates.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Real Finset Scales
variable {n m p e A N i : ℕ} {W β ξ D : ℝ}

def levels (m : ℕ) := 2 * depth m + 3

def stageRadius (N A m i : ℕ) :=
  (precisionBase N ^ stageNat A (depth m) i)⁻¹

def extraRate (m : ℕ) (β : ℝ) (i : ℕ) :=
  β * (1 - root8 (point (depth m) i)) + 1 / 1000

structure LabelParameters (n m p e N A : ℕ) (W ξ β D : ℝ) : Prop where
  large : 3 ≤ n
  bits : n ≤ N
  size : p ≤ n ^ 2
  rows : 2 ≤ m
  upper : m ≤ n ^ 2
  rank : e ≤ m
  start : n ^ 100 ≤ A
  wide : (n : ℝ) ^ 1000 ≤ W
  finite : W ≤ (2 : ℝ) ^ N
  positive : 0 ≤ ξ
  height : 1 ≤ D
  cost : β = logb W D + 3 / 100 * (e : ℝ)
  low : β ≤ ξ * m
  bound : β ≤ (n : ℝ) ^ 2

structure LabelCode (e p : ℕ) where
  basis : Matrix (Fin e) (Fin p) ℤ
  minor : Fin e ↪ Fin p
  coords : Fin e → ℝ

def LabelCode.key (c : LabelCode e p) := c.basis.submatrix id c.minor

structure GoodLabels (n m N A : ℕ) (W ξ β D : ℝ) (c : LabelCode e p) : Prop where
  keyLower : ∀ i, 1 ≤ rowLength (c.key i)
  keyUpper : (∏ i, rowLength (c.key i)) ≤ (n : ℝ) ^ (7 * e) * D
  included : ∀ j, c.basis.col j ∈ labelBox c.key
  full : ((labelBox c.key).card : ℝ) ≤ (n : ℝ) ^ (2 * e) * D
  initial : ((labelBox c.key).card : ℝ) ≤ W ^ β
  model : ∃ v, ShortModel c.basis c.coords n v W ((precisionBase N ^ A)⁻¹) β ∧
    ∀ s : ℕ, 1 ≤ s → s ≤ A →
      let F := profile W v ((precisionBase N ^ s)⁻¹)
      β * root8 (s / (A : ℝ)) ≤ F ∧ β - F ≤ ξ * m * logb n (A / (s : ℝ))

variable {c : LabelCode e p}
variable (d : LabelParameters n m p e N A W ξ β D)

theorem LabelParameters.one_lt (d : LabelParameters n m p e N A W ξ β D) :
    1 < W := wide_gt_one ((show 2 ≤ 3 by decide).trans d.large) d.wide

theorem LabelParameters.cost_nonneg (d : LabelParameters n m p e N A W ξ β D) :
    0 ≤ β := d.cost.symm ▸ add_nonneg (logb_nonneg d.one_lt d.height) (by positivity)

include d in
theorem retained_bounds (hc : GoodLabels n m N A W ξ β D c)
    (hi : 1 ≤ i) (hi' : i ≤ levels m) (S : Finset (Fin e → ℤ)) (center : ℝ)
    (hS : S ⊆ labelBox c.key)
    (ht : ∀ z ∈ S, |realVec z ⬝ᵥ c.coords - center| ≤ 2 * stageRadius N A m i) :
    (S.card : ℝ) ≤ W ^ (listExponent n m A β ξ i) ∧
    (S.card : ℝ) ≤ W ^ (extraRate m β i) ∧
    (i = levels m → S.card ≤ 1) := by
  obtain ⟨v,hv,hboth⟩ := hc.model
  obtain ⟨hs,hs'⟩ := stageNat_bounds d.large d.rows d.upper d.start hi hi'
  have hn₂ := (show 2 ≤ 3 by decide).trans d.large
  obtain ⟨hw,hunique⟩ := hv.window hn₂ d.bits d.size d.wide d.finite
    (by omega) hs' S center (fun z hz => labelBox_lift c.basis c.minor z (hS hz)) ht
  obtain ⟨hfirst,hsecond⟩ := hboth (stageNat A (depth m) i - 1) (by omega) (by omega)
  have hextra : β - profile W v ((precisionBase N ^
      (stageNat A (depth m) i - 1))⁻¹) ≤ extraRate m β i := by
    refine le_trans ?_ (label_rounding d.large d.rows d.upper d.start
      d.cost_nonneg d.bound hi hi')
    linarith only [hfirst]
  refine ⟨hw.trans (rpow_le_rpow_of_exponent_le d.one_lt.le ?_),
    hw.trans (rpow_le_rpow_of_exponent_le d.one_lt.le hextra), ?_⟩
  · rw [listExponent, if_neg (by omega : i ≠ 0)]
    exact hsecond
  · intro h
    apply hunique
    refine hextra.trans ?_
    rw [h, levels, extraRate, point_last, root8, Real.one_rpow]
    linarith

include d in
/-- Replacing the original primitive matrix by the short basis does not
change the subspace, the height, or the vector of projected entries. -/
theorem encode_space (Q : Matrix (Fin e) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) (hd : height Q = D)
    (v v₀ : Fin p → ℝ) (hmem : v₀ ∈ realRowSpace Q)
    (hclose : (∑ k, (v k - v₀ k) ^ 2) ≤ ((precisionBase N ^ A)⁻¹) ^ 2)
    (hopt : profile W v ((precisionBase N ^ A)⁻¹) = β)
    (hboth : ∀ s : ℕ, 1 ≤ s → s ≤ A →
      let F := profile W v ((precisionBase N ^ s)⁻¹)
      β * root8 (s / (A : ℝ)) ≤ F ∧ β - F ≤ ξ * m * logb n (A / (s : ℝ))) :
    ∃ c : LabelCode e p, GoodLabels n m N A W ξ β D c ∧
      realRowSpace c.basis = realRowSpace Q ∧ (toReal c.basis)ᵀ *ᵥ c.coords = v₀ := by
  have hn₂ := (show 2 ≤ 3 by decide).trans d.large
  obtain ⟨M,hM,hL,_,hshort⟩ := lemma8_basis Q hQ hn₂ d.size
  have hspace := rowSpace_eq_of_range_eq hM hQ hL
  have hm := height_eq_of_realRowSpace_eq hM hQ hspace
  rw [← hm] at hshort
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) hn₂)
  have hw := (pow_le_pow_right₀ hn₁ (by decide : 400 ≤ 1000)).trans d.wide
  obtain ⟨f,_,hlo,hup,hinc,hfull,hini⟩ := label_box M hM hn₂ d.size hw hshort
  have he := hm.trans hd
  rw [he] at hup hfull hini
  rw [← d.cost] at hini
  rw [← hspace] at hmem
  obtain ⟨θ,hθ⟩ := (mem_realRowSpace M _).mp hmem
  refine ⟨⟨M,f,θ⟩, ⟨hlo,hup,hinc,hfull,hini,⟨v,?_,hboth⟩⟩,hspace,hθ⟩
  refine ⟨hM,hshort,?_,hopt,?_⟩
  · rw [← hθ] at hclose
    exact hclose
  · exact d.cost.trans (by rw [he])

end SmoothedSDP.Lattice
