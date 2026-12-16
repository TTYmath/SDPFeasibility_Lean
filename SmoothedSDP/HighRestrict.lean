import SmoothedSDP.HighBoostBase
import SmoothedSDP.HighShift

/-!
# Restricting to one record and one safe shift

The letter selection pays for the loss at the boundary of the chosen grid.
Each surviving input still contributes the remaining induction gain.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Real Finset

variable {Ω : Type} {p d : ℕ} {H : ℝ}

theorem choose_shift (hd : 0 < d) (hH : (d : ℝ) * 4 < H)
    (S : Finset Ω) (b : Ω → E d) (k : ℝ) :
    ∃ α : Fin (2 * d), ∃ T : Finset Ω, T ⊆ S ∧ (S.card : ℝ) ≤ 2 * T.card ∧
      ∀ u ∈ T, ∀ i : Fin d, ShiftSafe H⁻¹ (b u i / k) α := by
  have h₀ : 0 < H := lt_trans (by positivity) hH
  have hν : 2 * H⁻¹ * ((2 * d : ℕ) : ℝ) < 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one h₀]
    push_cast
    linarith only [hH]
  obtain ⟨a,T,ht,hc,hb⟩ := grid_retention S 1 d (2 * d) (by omega) (by omega)
    hν (fun _ _ u i => b u i / k)
  exact ⟨a 0,T,ht,by exact_mod_cast hc,hb 0 zero_lt_one⟩

variable {base : Ω → ArrayZ p d} {S T U : Finset Ω} {L : Submodule ℝ (E p)}
  {K : Submodule ℝ (E d)} {A g g' x budget : ℝ}

theorem Boost.restrict (h : Boost base T L K A g)
    (hg : g' * (S.card : ℝ) ≤ g * T.card) (ht : T ⊆ S) : Boost base S L K A g' := by
  obtain ⟨V,hv,hs⟩ := h
  refine ⟨V,hg.trans hv,?_⟩
  intro D hD
  obtain ⟨u,hu,hd⟩ := hs D hD
  exact ⟨u,ht hu,hd⟩

theorem Boost.inactive {W : ℝ} (hi : Function.Injective base) (hw : 1 < W)
    (hx : x ≤ budget) (hA : 0 ≤ A) (S : Finset Ω)
    (L : Submodule ℝ (E p)) (K : Submodule ℝ (E d)) :
    Boost base S L K A (W ^ ((x - budget) / 2)) :=
  (Boost.start hi S L K).mono le_rfl le_rfl hA
    (Real.rpow_le_one_of_one_le_of_nonpos hw.le (by linarith only [hx]))

variable {W q : ℕ}

theorem gain_combine_real
    (h : 4 * (S.card : ℝ) * (W : ℝ) ^ ((logb W q + 18 / 100) / 2) ≤
      (T.card : ℝ) * ⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊)
    (ht : (T.card : ℝ) ≤ 2 * U.card) (hw : 1 < (W : ℝ)) :
    (2 * (W : ℝ) ^ ((x - budget) / 2)) * S.card ≤
      ((⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊ : ℝ) *
        (W : ℝ) ^ ((x - (budget + logb W q + 18 / 100)) / 2)) * U.card := by
  let w := (logb W q + 18 / 100) / 2
  let v := (x - (budget + logb W q + 18 / 100)) / 2
  let J : ℝ := ⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊
  have hw₀ := zero_lt_one.trans hw
  have hm : 4 * (S.card : ℝ) * (W : ℝ) ^ w ≤ 2 * U.card * J :=
    h.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  have he : (x - budget) / 2 = w + v := by unfold w v; ring
  rw [he, rpow_add hw₀]
  calc
    _ = 4 * (S.card : ℝ) * (W : ℝ) ^ w * ((W : ℝ) ^ v / 2) := by ring
    _ ≤ 2 * U.card * J * ((W : ℝ) ^ v / 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = J * (W : ℝ) ^ v * U.card := by ring

theorem gain_combine
    (h : 4 * (S.card : ℝ) * (W : ℝ) ^ ((logb W q + 18 / 100) / 2) ≤
      (T.card : ℝ) * ⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊)
    (ht : T.card ≤ 2 * U.card) (hw : 1 < (W : ℝ)) :
    (2 * (W : ℝ) ^ ((x - budget) / 2)) * S.card ≤
      ((⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊ : ℝ) *
        (W : ℝ) ^ ((x - (budget + logb W q + 18 / 100)) / 2)) * U.card :=
  gain_combine_real h (by exact_mod_cast ht) hw

end SmoothedSDP.Translation
