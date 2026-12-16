import SmoothedSDP.DyadicCount
import SmoothedSDP.Lemma8
import SmoothedSDP.RationalSpace

/-!
# Equation (28). Counting rational subspaces in the vector case

The list is independent of the direction being approximated. Both the
dyadic bound and an explicit power bound are given for actual subspaces.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real Module
variable {e m n : ℕ} {D W β T : ℝ}

theorem rowSpace_eq_of_range_eq {B Q : Matrix (Fin e) (Fin m) ℤ}
    (hB : Function.Surjective B.mulVec) (hQ : Function.Surjective Q.mulVec)
    (h : Set.range Bᵀ.mulVec = Set.range Qᵀ.mulVec) :
    realRowSpace B = realRowSpace Q := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (by
    rw [finrank_realRowSpace hQ, finrank_realRowSpace hB])
  rw [realRowSpace, range_toLin', Matrix.col_transpose]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change realVec (B.row i) ∈ realRowSpace Q
  rw [integer_mem_realRowSpace hQ]
  change B.row i ∈ Set.range Qᵀ.mulVec
  rw [← h]
  exact ⟨Pi.single i 1, mulVec_single_one Bᵀ i⟩

theorem count_spaces (e : ℕ) (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hD : 1 ≤ D) :
    let T := (n : ℝ) ^ (7 * e) * D
    ∃ S : Finset (Submodule ℝ (Fin m → ℝ)),
      (S.card : ℝ) ≤ ((⌈logb 2 T⌉₊ + 1 : ℕ) : ℝ) ^ e * ((6 : ℝ) ^ e * T) ^ m ∧
      ∀ V, RationalSpan V → finrank ℝ V = e → spaceHeight V ≤ D → V ∈ S := by
  classical
  intro T
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hD
  obtain ⟨M, hc, hall⟩ := count_bases (e := e) (m := m) hT
  refine ⟨M.image realRowSpace, (Nat.cast_le.mpr card_image_le).trans hc, ?_⟩
  intro V hv he hd
  obtain ⟨j,Q,hQ,hj,hvQ,_⟩ := rational_space V hv
  have : j = e := hj.trans he
  clear hj
  subst j
  have hV : V = realRowSpace Q := Submodule.ext (fun x => hvQ x)
  rw [hV, spaceHeight_realRowSpace hQ] at hd
  obtain ⟨B,hB,heq,hl,hp⟩ := lemma8_basis Q hQ hn hm
  exact mem_image.mpr ⟨B, hall B hl (hp.trans (mul_le_mul_of_nonneg_left hd (by positivity))),
    (rowSpace_eq_of_range_eq hB hQ heq).trans hV.symm⟩

private theorem dyadic_loss (hT : 1 ≤ T) : ((⌈logb 2 T⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * T := by
  have ht := zero_lt_one.trans_le hT
  have h₂ : 1 / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have hl : logb 2 T ≤ 2 * (T - 1) := by
    rw [logb, div_le_iff₀ (by linarith : 0 < log 2)]
    exact (log_le_sub_one_of_pos ht).trans (by nlinarith)
  push_cast
  linarith [Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2) hT)]

/-- The power bound holds simultaneously for all rational spaces of
the given rank and height at most D, whenever D ≤ W^β. -/
theorem count_x (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (he : e ≤ m)
    (hD : 1 ≤ D) (hW : 1 < W) (hb : logb W D ≤ β) :
    ∃ S : Finset (Submodule ℝ (Fin m → ℝ)),
      (S.card : ℝ) ≤ (n : ℝ) ^ (18 * e * m) * D ^ m * W ^ (β * e) ∧
      ∀ V, RationalSpan V → finrank ℝ V = e → spaceHeight V ≤ D → V ∈ S := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hd := zero_lt_one.trans_le hD
  let T := (n : ℝ) ^ (7 * e) * D
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn₁) hD
  obtain ⟨S, hc, hs⟩ := count_spaces e hn hm hD
  refine ⟨S, hc.trans ?_, hs⟩
  have h₁ : ((⌈logb 2 T⌉₊ + 1 : ℕ) : ℝ) ^ e ≤ (n : ℝ) ^ (8 * e * m) * W ^ (β * e) := by
    rw [rpow_mul_natCast (zero_lt_one.trans hW).le]
    calc
      _ ≤ (2 * T) ^ e := pow_le_pow_left₀ (by positivity) (dyadic_loss hT) _
      _ = (2 * (n : ℝ) ^ (7 * e)) ^ e * D ^ e := by rw [← mul_pow, mul_assoc]
      _ ≤ ((n : ℝ) ^ (8 * e)) ^ e * (W ^ β) ^ e := by
        by_cases he₀ : e = 0
        · simp [he₀]
        gcongr
        · rw [show 8 * e = 1 * e + 7 * e by omega, pow_add, one_mul]
          exact mul_le_mul_of_nonneg_right (hn'.trans (le_self_pow₀ hn₁ he₀)) (by positivity)
        · exact (logb_le_iff_le_rpow hW hd).mp hb
      _ ≤ _ := by
        rw [← pow_mul]
        gcongr
  have h₂ : ((6 : ℝ) ^ e * T) ^ m ≤ (n : ℝ) ^ (10 * e * m) * D ^ m := by
    rw [pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by unfold T; positivity)
    unfold T
    rw [← mul_assoc, show 10 * e = 3 * e + 7 * e by omega, pow_add, pow_mul (n : ℝ) 3 e]
    have h₆ : (6 : ℝ) ≤ (n : ℝ) ^ 3 := (by norm_num : (6:ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) hn' _)
    gcongr
  calc
    _ ≤ _ := mul_le_mul h₁ h₂ (by unfold T; positivity) (by positivity)
    _ = _ := by
      rw [show 18 * e * m = 8 * e * m + 10 * e * m by ring, pow_add]
      ring

end SmoothedSDP.Lattice
