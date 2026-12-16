import SmoothedSDP.Choice
import SmoothedSDP.Counts

/-!
# The exceptional event partition, equations (13)–(17)

A label stores the direction, precision, dimension and squared covolume.
The subspace itself is not encoded in the label. The resulting event
includes every optimal choice satisfying the displayed inequalities,
so the proof requires no tie-breaking convention.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Scales
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
variable {n N m : ℕ} {W ξ B : ℝ} {p : Bool → ℕ}

abbrev Label := Bool × ℕ × ℕ × ℕ

def labels (n m : ℕ) (W ξ : ℝ) : Finset Label :=
  univ ×ˢ Icc 1 (n ^ 160) ×ˢ Icc 1 (n ^ 2) ×ˢ Icc 1 ⌊W ^ (2 * ξ * m)⌋₊

def beta (W : ℝ) (a : Label) := logb W (sqrt a.2.2.2) + 3 / 100 * (a.2.2.1 : ℝ)

theorem label_bound (hn : 2 ≤ n) (hw : 1 < W) (hB : 163 ≤ B) :
    ((labels n m W ξ).card : ℝ) ≤ (n : ℝ) ^ B * W ^ (2 * ξ * m) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hw₀ := zero_lt_one.trans hw
  have hpow : (n : ℝ) ^ (163 : ℕ) ≤ (n : ℝ) ^ B := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hB)
  simp only [labels, card_product, card_univ, Fintype.card_bool, Nat.card_Icc,
    Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  calc
    _ ≤ (n : ℝ) * ((n : ℝ) ^ 160 * ((n : ℝ) ^ 2 * W ^ (2 * ξ * m))) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = (n : ℝ) ^ (163 : ℕ) * W ^ (2 * ξ * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

def high (v : ∀ k, Fin (p k) → ℝ) (W ξ : ℝ) (n N m : ℕ) :=
  ∀ k, ξ * m ≤ profile W (v k) ((precisionBase N ^ (n ^ 160))⁻¹)

/-- Conditions on a low-cost input, independent of any enumeration of
the subspaces of the selected dimension and height. -/
def selected (v : ∀ k, Fin (p k) → ℝ) (W ξ : ℝ) (n N m : ℕ) (a : Label) : Prop :=
  let k := a.1
  let A := a.2.1
  let e := a.2.2.1
  let β := beta W a
  let F := fun l s => profile W (v l) ((precisionBase N ^ s)⁻¹)
  ¬high v W ξ n N m ∧ n ^ 100 ≤ A ∧ A ≤ n ^ 160 ∧ 1 ≤ e ∧
    3 / 100 * (e : ℝ) ≤ β ∧ β < ξ * m ∧ F k A = β ∧
    (∃ Q : Matrix (Fin e) (Fin (p k)) ℤ, Admissible Q (v k) ((precisionBase N ^ A)⁻¹) ∧
      height Q = sqrt a.2.2.2) ∧
    (∀ l s, 1 ≤ s → s ≤ n ^ 160 →
      score n (ξ * m) β A ≤ score n (ξ * m) (F l s) s) ∧
    (∀ l s, 1 ≤ s → s ≤ A →
      β * root8 (s / (A : ℝ)) ≤ F l s ∧ β - F l s ≤ ξ * m * logb n (A / (s : ℝ)))

theorem classify (v : ∀ k, Fin (p k) → ℝ)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n ^ 2)
    (hp : ∀ k, p k ≤ n ^ 2) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hw : 1 < W)
    (hv : ∀ k, 1 ≤ ∑ i, (v k i) ^ 2) :
    high v W ξ n N m ∨ ∃ a ∈ labels n m W ξ, selected v W ξ n N m a := by
  by_cases h : high v W ξ n N m
  · exact Or.inl h
  right
  obtain ⟨k, A, e, Q, ha, he, he₁, hlo, hhi, hA, hAT, _, hscore, hboth⟩ :=
    pair_choice v hn hm hmn hξ hξ' hw hv (show ∃ k,
      profile W (v k) ((precisionBase N ^ (n ^ 160))⁻¹) < ξ * m from by
        unfold high at h
        push Not at h
        exact h)
  let u := (Q * Q.transpose).det.toNat
  have hdet := gram_det_ge_one Q ha.1
  have hu : 1 ≤ u := by unfold u; omega
  have hc : (u : ℝ) = ((Q * Q.transpose).det : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (zero_le_one.trans hdet))
  have hh : height Q = sqrt u := by rw [hc]; rfl
  have hw₀ := zero_lt_one.trans hw
  have hcost : logb W (height Q) ≤ ξ * m := by
    linarith only [he, hhi, Nat.cast_nonneg (α := ℝ) e]
  have hu' : u ≤ ⌊W ^ (2 * ξ * m)⌋₊ := by
    apply Nat.le_floor
    have ht := rpow_le_rpow_of_exponent_le hw.le hcost
    rw [rpow_logb hw₀ hw.ne' (zero_lt_one.trans_le (one_le_height ha.1)), hh] at ht
    rw [show 2 * ξ * (m : ℝ) = ξ * m * ((2 : ℕ) : ℝ) by push_cast; ring,
      rpow_mul_natCast hw₀.le, ← sq_sqrt (Nat.cast_nonneg (α := ℝ) u)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) ht _
  let a : Label := (k, A, e, u)
  have hA₁ : 1 ≤ A := (Nat.one_le_pow 100 n (by omega)).trans hA
  refine ⟨a, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_Icc.mpr ⟨hA₁,hAT⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨he₁,(rows_le_cols Q ha.1).trans (hp k)⟩,
      mem_Icc.mpr ⟨hu, hu'⟩⟩⟩⟩, ?_⟩
  have hβ : profile W (v k) ((precisionBase N ^ A)⁻¹) = beta W a := by
    rw [he, hh]
    rfl
  refine ⟨h, hA, hAT, he₁, ?_, ?_, hβ, ⟨Q, ha, hh⟩, ?_, ?_⟩
  · exact hlo.trans_eq hβ
  · exact hβ.symm.trans_lt hhi
  · rw [← hβ]
    exact hscore
  · rw [← hβ]
    exact hboth

open Classical in
def part (S : Finset Ω) (P : ↥S → Prop) : Finset Ω :=
  (S.attach.filter P).image Subtype.val

omit [Fintype Ω] in
theorem mem_part {P : ↥S → Prop} (x : ↥S) (hx : P x) : x.val ∈ part S P := by
  classical
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, hx⟩, rfl⟩

/-- Only the three probability inequalities remain as event bounds. -/
structure RowBounds (S : Finset Ω) (v : ↥S → ∀ k, Fin (p k) → ℝ)
    (n N m : ℕ) (W ξ B : ℝ) : Prop where
  translation : prob (part S fun x => high (v x) W ξ n N m) ≤ W ^ (-(ξ * m) / 360)
  subspace : ∀ a ∈ labels n m W ξ, let e : ℝ := a.2.2.1
    prob (part S fun x => selected (v x) W ξ n N m a) ≤
      (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m)

theorem RowBounds.counts {v : ↥S → ∀ k, Fin (p k) → ℝ}
    (h : RowBounds S v n N m W ξ B) (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n ^ 2)
    (hp : ∀ k, p k ≤ n ^ 2) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hw : 1 < W)
    (hB : 163 ≤ B) (hv : ∀ x k, 1 ≤ ∑ i, (v x k i) ^ 2) :
    Nonempty (ThreeCounts S n W m B ξ Label) := by
  refine ⟨⟨part S (fun x => high (v x) W ξ n N m), labels n m W ξ,
    fun a => part S (fun x => selected (v x) W ξ n N m a),
    fun a => (a.2.2.1 : ℝ), ?_, h.translation, label_bound hn hw hB, ?_, h.subspace⟩⟩
  · intro x hx
    let u : ↥S := ⟨x,hx⟩
    rcases classify (N := N) (v u) hn hm hmn hp hξ hξ' hw (hv u) with hh | ⟨a, ha, hs⟩
    · exact mem_union_left _ (mem_part u hh)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_part u hs⟩)
  · intro a ha
    have h₁ := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp ha).2).2).1).1
    exact_mod_cast h₁

end SmoothedSDP.Lattice
