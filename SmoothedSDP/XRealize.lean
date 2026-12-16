import SmoothedSDP.XRowTest
import SmoothedSDP.XHarmonic
import SmoothedSDP.VectorStar

/-!
# Realization of the reverse tests by the contact data

For a fixed first draw one common family represents all successful
second draws. The fitted parameters can vary with the second draw.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Contact Scales MvPolynomial

variable {n m N ℓ s e : ℕ} {k : XShape n m}
  {V : Fin m → Matrix (Fin n) (Fin n) ℝ} {δ : Matrix (Fin (m - e)) (Fin m) ℝ}

namespace XBasis
variable (D : XBasis n (e + 1))

def Fits (k : XShape n m) (N s : ℕ) (V : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin e) (Fin m) ℤ) : Prop :=
  ∀ (x₀ : Fin m → ℝ) (t : ℝ), x₀ ∈ realRowSpace Q →
    ∀ (τ : Equiv.Perm (Fin n)) (P : XPivot (xStar N s V A₀ x₀ t) τ),
      (∀ j : Fin n, k.r ≤ j.val → k.σ j = τ j) →
      ∃ θ, eval θ D.q ≠ 0 ∧ (∀ a j, |D.mat θ a j| ≤ (2 : ℝ) ^ n) ∧
        ∀ a j, k.r ≤ j.val → D.mat θ a j = P.U a j

theorem exists_fits (k : XShape n m) (N s : ℕ) (V : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin e) (Fin m) ℤ) :
    ∃ D : XBasis n (e + 1), D.Fits k N s V A₀ Q := by
  obtain ⟨F,q,hF,hq,h⟩ := harmonic_polynomial k (starPoly N s V A₀ Q) (starPoly_degree _ _ _ _ _)
  let D : XBasis n (e + 1) := ⟨F,q,hF,hq⟩
  refine ⟨D,?_⟩
  intro x₀ t hx τ P ht
  obtain ⟨θ,rfl,rfl⟩ := exists_vectorX hx t
  have he : (starPoly N s V A₀ Q).map (eval θ) = xStar N s V A₀ (vectorX Q θ) (θ 0) := by
    ext i j
    exact eval_starPoly _ _ _ _ _ _ _ _
  obtain ⟨hne,hval,hzero⟩ := h θ _ τ P he ht
  have hu (a j : Fin n) (hj : k.r ≤ j.val) : D.mat θ a j = P.U a j := by
    change eval θ (F a j) / eval θ q = _
    rw [hval _ _ hj,mul_div_cancel_left₀ _ hne]
  refine ⟨θ,hne,fun a j => ?_,hu⟩
  by_cases hj : k.r ≤ j.val
  · rw [hu _ _ hj]
    exact P.ubound _ _
  · change |eval θ (F a j) / eval θ q| ≤ _
    rw [hzero _ _ (lt_of_not_ge hj),zero_div,abs_zero]
    positivity

variable {H Y : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)}

theorem stage_one_le (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hs : n ^ 100 ≤ s)
    {i : ℕ} (hi : i < levels m) :
    stageNat s (depth m) 1 ≤ stageNat s (depth m) (i+1) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h := stageNat_gap hn hm hmn hs (i := i+1) hi
    exact (ih (by omega)).trans (by omega)

set_option maxHeartbeats 650000 in
-- The same dependent parameter family must work for all retained levels.
theorem realize (P : XPivot H τ) (fit : k.Fits N s H τ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hs : n ^ 100 ≤ s) (hℓ : ℓ ≤ N)
    (hY : Y.IsSymm) (hy : ∀ a b, |Y a b| ≤ 1)
    (hf : Real.sqrt (∑ j, ∑ l, (H * Y) j l ^ 2) ≤ (precisionBase N ^ (s - 3))⁻¹)
    {u : ℝ} (hu : |u| ≤ contactScale N)
    (hV : ∀ j a b, |V j a b| ≤ inputBudget N) (hd : ∀ l j, |δ l j| ≤ 1)
    {θ : Fin (e + 1) → ℝ} (hq : eval θ D.q ≠ 0)
    (hb : ∀ a j, |D.mat θ a j| ≤ (2 : ℝ) ^ n)
    (hU : ∀ a j, k.r ≤ j.val → D.mat θ a j = P.U a j)
    (b : Fin m → ℝ) {h : ℝ} (hh : max ‖θ‖ |eval θ D.q|⁻¹ ≤ h) :
    ∃ Y' : Matrix (Fin n) (Fin n) ℝ,
      (∀ i < levels m, ∀ a c, |Y' a c - Y a c| ≤
        (precisionBase N ^ (s - stageNat s (depth m) (i+1) - 12))⁻¹) ∧
      k.Reaches N s ((2 : ℝ) ^ ℓ) (D.row k N s ℓ h V b δ)
        (fun l z => xRow V b (δ l) Y' u (xSampleMat z)) := by
  have ht (a) : |θ a| ≤ h := (Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm θ a).trans ((le_max_left _ _).trans hh))
  let p (i : ℕ) : D.Params k N s h i :=
    ⟨(θ,k.trueG i P Y u),D.guards_of hq hb ((le_max_right _ _).trans hh),ht,
      k.trueG_le P fit hn hm hmn hnN hs hy hf hu i⟩
  have heq (i : ℕ) (l : Fin (m - e)) (z : XSample n ℓ) :
      D.row k N s ℓ h V b δ i (p i) l z =
        xRow V b (δ l) (P.tailY Y (k.a i)) u (xSampleMat z) := by
    change xRow V b (δ l) (D.lift θ (k.trueG i P Y u)) u _ = _
    rw [D.lift_eq P k hU hY]
  have herr (i : ℕ) (hi : i < levels m) (ha : k.r < k.a i) (a c : Fin n) :
      |P.tailY Y (k.a i) a c - Y a c| ≤
        (precisionBase N ^ (s - stageNat s (depth m) (i+1) - 5))⁻¹ := by
    have hgap := stage_complement hn hm hmn hs (i := i+1) hi
    rw [abs_sub_comm]
    exact P.tailY_error hnN hY hf (by omega) (fit.2.2 i hi ha) a c
  by_cases h0 : k.r < k.a 0
  · refine ⟨P.tailY Y (k.a 0),fun i hi a c => ?_, fun _ => ⟨p 0,funext fun l =>
      funext fun z => heq 0 l z⟩, fun hc => (h0.ne hc.symm).elim⟩
    have hh1 := stage_one_le hn hm hmn hs hi
    exact (herr 0 (levels_pos m) h0 a c).trans
      (xRadius_mono _ (tsub_le_tsub (Nat.sub_le_sub_left hh1 s) (by decide : 5 ≤ 12)))
  · refine ⟨Y,?_,fun ha => (h0 ha).elim,?_⟩
    · intro i _ a c
      rw [sub_self,abs_zero]
      exact inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le _)
    · intro _ i _ hi ha
      refine ⟨p i,fun l z => ?_⟩
      rw [heq]
      exact xRow_transfer hnN hmN (one_le_pow₀ one_le_two)
        (pow_le_pow_right₀ one_le_two hℓ) (stage_complement hn hm hmn hs (i := i+1) hi)
        hV (xSampleMat_bound hℓ z) (hd l)
        (fun a c => (herr i hi ha a c).trans (xRadius_mono _ (by omega))) b u

end XBasis
end SmoothedSDP.Lattice
