import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accounting for the exponents of the multiscale tests

Stages and equation ranks start at zero. At stage i, the forward exponent is
α (i+1) with α 0 = 0. In the opposite order the exponent is ψ i (the paper's
ψ_{i+1}), with ψ L = 0. Natural number subtraction takes the positive part.
The sequences may be continued constantly beyond the last stage.
-/

noncomputable section
namespace SmoothedSDP.Savings
open Finset

/-- The number of remaining tests at each stage is n i. -/
def forward (L : ℕ) (α : ℕ → ℝ) (n : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range L, (α (i + 1) - α i) * (n i : ℝ)

/-- The saving for a test that visits stages in decreasing index order. -/
def backward (L : ℕ) (ψ : ℕ → ℝ) (n : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range L, (ψ i - ψ (i + 1)) * (n i : ℝ)

private theorem initial {n : ℕ → ℕ} (hn : Antitone n) (q L : ℕ) :
    ∃ j ≤ L, ∀ i < L, q < n i ↔ i < j := by
  induction L with
  | zero => exact ⟨0, le_rfl, fun i hi => by omega⟩
  | succ L ih =>
    by_cases h : q < n L
    · refine ⟨L + 1, le_rfl, fun i hi => ⟨fun _ => hi, fun _ => ?_⟩⟩
      exact h.trans_le (hn (by omega))
    obtain ⟨j, hj, hcut⟩ := ih
    refine ⟨j, by omega, fun i hi => ?_⟩
    by_cases he : i = L
    · subst i; omega
    exact hcut i (by omega)

private theorem prefix_sum {L j : ℕ} {p : ℕ → Prop} [DecidablePred p] (f : ℕ → ℝ)
    (hj : j ≤ L) (hcut : ∀ i < L, p i ↔ i < j) :
    (∑ i ∈ range L, if p i then f i else 0) = ∑ i ∈ range j, f i := by
  rw [← sum_filter]
  have he : (range L).filter p = range j := by
    ext i
    simp only [mem_range, mem_filter]
    exact ⟨fun h => (hcut i h.1).mp h.2,
      fun h => ⟨h.trans_le hj, (hcut i (h.trans_le hj)).mpr h⟩⟩
  rw [he]

private theorem expand (J L : ℕ) (f : ℕ → ℝ) (n : ℕ → ℕ) :
    (∑ i ∈ range L, f i * (min J (n i) : ℕ)) =
      ∑ q ∈ range J, ∑ i ∈ range L, if q < n i then f i else 0 := by
  rw [sum_comm (s := range J)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [prefix_sum (fun _ => f i) (min_le_left J (n i)) (fun q hq => by omega)]
  simp [mul_comm]

/-- Equation (saving). The added zero implements max ∅ = 0. -/
theorem saving {L J : ℕ} {α : ℕ → ℝ} {d : ℕ → ℕ}
    (hα : Monotone α) (h0 : α 0 = 0) (hd : Monotone d) :
    forward L α (fun i => J - d i) =
      ∑ q ∈ range J, sSup (insert 0 {v : ℝ | ∃ i < L, q < J - d i ∧ v = α (i + 1)}) := by
  let n := fun i => J - d i
  have hn : Antitone n := fun _ _ h => Nat.sub_le_sub_left (hd h) _
  have h := expand J L (fun i => α (i + 1) - α i) n
  simp only [n, min_eq_right (Nat.sub_le _ _)] at h
  refine h.trans (sum_congr rfl (fun q _ => ?_))
  obtain ⟨j, hj, hcut⟩ := initial hn q L
  rw [prefix_sum (fun i => α (i + 1) - α i) hj hcut, sum_range_sub, h0, sub_zero]
  symm
  apply IsGreatest.csSup_eq
  constructor
  · cases j with
    | zero => exact Set.mem_insert_iff.mpr (Or.inl h0)
    | succ j =>
      exact Set.mem_insert_iff.mpr (Or.inr ⟨j, hj, (hcut j hj).mpr (by omega), rfl⟩)
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨i, hi, hq, rfl⟩
    · rw [← h0]; exact hα (Nat.zero_le _)
    · exact hα ((hcut i hi).mp hq)

/-- A loss of at most l equations at each stage costs at most l times
the total increase in the exponent. -/
theorem loss {L l : ℕ} {n r : ℕ → ℕ} {f : ℕ → ℝ}
    (hf : ∀ i < L, 0 ≤ f i) (hl : ∀ i < L, n i ≤ r i + l) :
    (∑ i ∈ range L, f i * (n i : ℝ)) ≤
      (∑ i ∈ range L, f i * (r i : ℝ)) + (∑ i ∈ range L, f i) * l := by
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum (fun i hi => ?_)
  rw [← mul_add, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hl i (mem_range.mp hi)))
    (hf i (mem_range.mp hi))

theorem forward_loss {L l : ℕ} {n r : ℕ → ℕ} {φ : ℕ → ℝ}
    (hφ : Monotone φ) (h0 : φ 0 = 0) (hl : ∀ i < L, n i ≤ r i + l) :
    forward L φ n ≤ forward L φ r + φ L * l := by
  have h := loss (f := fun i => φ (i + 1) - φ i)
    (fun i _ => sub_nonneg.mpr (hφ (Nat.le_succ _))) hl
  rw [sum_range_sub, h0, sub_zero] at h
  exact h

theorem backward_loss {L l : ℕ} {n r : ℕ → ℕ} {ψ : ℕ → ℝ}
    (hψ : Antitone ψ) (hL : ψ L = 0) (hl : ∀ i < L, n i ≤ r i + l) :
    backward L ψ n ≤ backward L ψ r + ψ 0 * l := by
  have h := loss (f := fun i => ψ i - ψ (i + 1))
    (fun i _ => sub_nonneg.mpr (hψ (Nat.le_succ _))) hl
  rw [sum_range_sub', hL, sub_zero] at h
  exact h

/-- Complementary test counts cover m ranks. For any given rank, the
forward test pays up to the last eligible stage and the reverse test
pays from the next one. The payment bound includes both endpoints. -/
theorem paired {L m : ℕ} {φ ψ : ℕ → ℝ} {h : ℕ → ℕ} {b : ℝ}
    (hh : Antitone h) (h0 : φ 0 = 0) (hL : ψ L = 0)
    (pay : ∀ i ≤ L, b ≤ φ i + ψ i) :
    (m : ℝ) * b ≤ forward L φ (fun i => min m (h i)) +
      backward L ψ (fun i => m - h i) := by
  have complement :
      backward L ψ (fun i => m - h i) =
      (∑ _ ∈ range m, ψ 0) - backward L ψ (fun i => min m (h i)) := by
    apply eq_sub_of_add_eq
    unfold backward
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ range L, (ψ i - ψ (i + 1)) * (m : ℝ) := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [← mul_add, ← Nat.cast_add, show m - h i + min m (h i) = m by omega]
      _ = _ := by rw [← sum_mul, sum_range_sub', hL]; simp [mul_comm]
  rw [complement]
  unfold forward backward
  rw [expand, expand, ← sum_sub_distrib, ← sum_add_distrib]
  calc
    (m : ℝ) * b = ∑ _ ∈ range m, b := by simp
    _ ≤ _ := by
      refine sum_le_sum (fun q _ => ?_)
      obtain ⟨j, hj, hcut⟩ := initial hh q L
      rw [prefix_sum (fun i => φ (i + 1) - φ i) hj hcut,
        prefix_sum (fun i => ψ i - ψ (i + 1)) hj hcut, sum_range_sub, sum_range_sub', h0]
      linarith only [pay j hj]

/-- The x case, with the exact stage losses e+1 and 2e+2 from the
table preceding (xfirst). The bound is explicit instead of O(eβ). -/
theorem x_bound {L m e : ℕ} {β : ℝ} {φ ψ : ℕ → ℝ} {h : ℕ → ℕ}
    (hh : Antitone h) (hφ : Monotone φ) (hψ : Antitone ψ)
    (h0 : φ 0 = 0) (hL : ψ L = 0)
    (pay : ∀ i ≤ L, β + 3 / 100 ≤ φ i + ψ i)
    (hφmax : φ L ≤ β + 1) (hψmax : ψ 0 ≤ β + 1) :
    (m : ℝ) * (β + 3 / 100) - (3 * (e : ℝ) + 3) * (β + 1) ≤
      forward L φ (fun i => h i - e - 1) +
      backward L ψ (fun i => m - h i - 2 * e - 2) := by
  have h1 := forward_loss (L := L) (l := e + 1) (n := fun i => min m (h i))
    (r := fun i => h i - e - 1) hφ h0 (fun i _ => by omega)
  have h2 := backward_loss (L := L) (l := 2 * e + 2) (n := fun i => m - h i)
    (r := fun i => m - h i - 2 * e - 2) hψ hL (fun i _ => by omega)
  have h3 := mul_le_mul_of_nonneg_right hφmax (by positivity : 0 ≤ (e : ℝ) + 1)
  have h4 := mul_le_mul_of_nonneg_right hψmax (by positivity : 0 ≤ 2 * (e : ℝ) + 2)
  push_cast at h1 h2
  linarith only [paired (m := m) hh h0 hL pay, h1, h2, h3, h4]

private theorem bands_aux (L : ℕ) (ψ : ℕ → ℝ) (j : ℕ → ℕ) :
    backward L ψ (fun i => ∑ l ∈ range (i + 1), j l) =
      (∑ i ∈ range L, (j i : ℝ) * ψ i) - ψ L * (∑ l ∈ range L, (j l : ℝ)) := by
  unfold backward
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (j i : ℝ) * ψ i),
      Nat.cast_sum, sum_range_succ (fun i => (j i : ℝ))]
    ring

/-- Summation by parts for pivot bands when the tests run in reverse. -/
theorem bands {L : ℕ} {ψ : ℕ → ℝ} (j : ℕ → ℕ) (hL : ψ L = 0) :
    backward L ψ (fun i => ∑ l ∈ range (i + 1), j l) =
      ∑ i ∈ range L, (j i : ℝ) * ψ i := by
  rw [bands_aux, hL, zero_mul, sub_zero]

/-- Equation (ysecond), starting from the actual number K of selected
columns and the prefix counts N in the core. -/
theorem y_bound {L J K m e : ℕ} {β : ℝ} {ψ : ℕ → ℝ} {N j : ℕ → ℕ}
    (hψ : Antitone ψ) (hL : ψ L = 0) (hψmax : ψ 0 ≤ β + 1)
    (hK : J ≤ K + e) (hN : ∀ i < L, N i ≤ J)
    (hcore : ∀ i < L, ∑ l ∈ range (i + 1), j l = N i - m) :
    (∑ i ∈ range L, (j i : ℝ) * ψ i) - (2 * (e : ℝ) + 1) * (β + 1) ≤
      backward L ψ (fun i => K - (m + 1 + e) - (J - N i)) := by
  have hl : ∀ i < L, (∑ l ∈ range (i + 1), j l) ≤
      K - (m + 1 + e) - (J - N i) + (2 * e + 1) := by
    intro i hi
    rw [hcore i hi]
    have := hN i hi
    omega
  have h := backward_loss (n := fun i => ∑ l ∈ range (i + 1), j l)
    (r := fun i => K - (m + 1 + e) - (J - N i)) (l := 2 * e + 1) hψ hL hl
  rw [bands j hL] at h
  push_cast at h
  linarith only [h, mul_le_mul_of_nonneg_right hψmax (by positivity : 0 ≤ 2 * (e : ℝ) + 1)]

/-- Deterministic exponent after subtracting the class-counting cost
in the Y case. Here c i is the position cost β(1-u_i ^ (1/8))+0.001. -/
theorem y_net {L J m e : ℕ} {β V P : ℝ} {c ψ : ℕ → ℝ} {j : ℕ → ℕ}
    (hβ : 3 / 100 * (e : ℝ) ≤ β)
    (hV : ((m - e - 1 : ℕ) : ℝ) * (β + 4 / 100) ≤ V)
    (hP : (∑ i ∈ range L, (j i : ℝ) * ψ i) - (2 * (e : ℝ) + 1) * (β + 1) ≤ P)
    (hj : ∑ i ∈ range L, j i = J - m)
    (hc : ∀ i < L, c i + 29 / 1000 ≤ ψ i) :
    (m : ℝ) * (3 / 100 * e + 4 / 100) + 29 / 1000 * ((J - m : ℕ) : ℝ) -
        (3 * (e : ℝ) + 2) * (β + 1) ≤
      V + P - (min m J : ℕ) * (β - 3 / 100 * e) -
        ∑ i ∈ range L, (j i : ℝ) * c i := by
  have hβ₀ : 0 ≤ β := (by positivity : 0 ≤ 3 / 100 * (e : ℝ)).trans hβ
  have hcnt : (m : ℝ) ≤ ((m - e - 1 : ℕ) : ℝ) + e + 1 := by
    exact_mod_cast (show m ≤ m - e - 1 + e + 1 by omega)
  have hrow := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ β + 4 / 100)
  have hsub := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left m J))
    (sub_nonneg.mpr hβ)
  have hextra : (∑ i ∈ range L, (j i : ℝ) * c i) + ((J - m : ℕ) : ℝ) * (29 / 1000) ≤
      ∑ i ∈ range L, (j i : ℝ) * ψ i := by
    rw [← hj, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum (fun i hi => ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hc i (mem_range.mp hi)) (by positivity)
  linarith only [hV, hP, hrow, hsub, hextra, Nat.cast_nonneg (α := ℝ) e]

private theorem eighth {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u ≤ u ^ (1 / 8 : ℝ) ∧ Real.sqrt u ≤ u ^ (1 / 8 : ℝ) := by
  constructor
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hu hu' (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) ≤ 1)
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hu hu' (by norm_num) (by norm_num)

/-- The five possibilities in the precision schedule: a square-root
step, its reflection, the middle pair, or either endpoint. The first
positive scale is δ. -/
def Neighbors (δ u v : ℝ) : Prop :=
  v = Real.sqrt u ∨ 1 - u = Real.sqrt (1 - v) ∨
    (u = 1 / 4 ∧ v = 3 / 4) ∨ v ≤ δ ∨ 1 - u ≤ δ

theorem neighbor_sum {u v δ : ℝ} (hδ : 0 ≤ δ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : Neighbors δ u v) :
    1 - δ ≤ u ^ (1 / 8 : ℝ) + (1 - v) ^ (1 / 8 : ℝ) := by
  obtain ⟨hu₁, hu₂⟩ := eighth hu hu'
  obtain ⟨hv₁, hv₂⟩ := eighth (sub_nonneg.mpr hv') (by linarith only [hv])
  rcases h with h | h | ⟨h, h'⟩ | h | h
  · linarith only [hδ, hu₂, hv₁, h]
  · linarith only [hδ, hu₁, hv₂, h]
  · have he : Real.sqrt u = 1 / 2 := by
      nlinarith only [h, Real.sq_sqrt hu, Real.sqrt_nonneg u]
    have he' : 1 - v = u := by linarith only [h, h']
    rw [he']
    linarith only [hδ, he, hu₂]
  · linarith only [h, hu₁, hu, hv₁]
  · linarith only [h, hu₁, hv₁, hv']

/-- The payment and extra payment inequalities for consecutive scales.
The first component covers φ₀ = 0 at the initial scale u = 0. -/
theorem payment {u v δ β φ ψ : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (htiny : β * δ ≤ 1 / 100)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : Neighbors δ u v)
    (hφ : β * u ^ (1 / 8 : ℝ) ≤ φ)
    (hψ : ψ = β * (1 - v) ^ (1 / 8 : ℝ) + 4 / 100) :
    β + 3 / 100 ≤ φ + ψ ∧ β * (1 - u ^ (1 / 8 : ℝ)) + 3 / 100 ≤ ψ := by
  have hsum := mul_le_mul_of_nonneg_left (neighbor_sum hδ hu hu' hv hv' h) hβ
  constructor <;> linarith only [hsum, htiny, hφ, hψ]

/-- The endpoint loss is small for δ ≤ m⁻⁸ and β ≤ m. -/
theorem endpoint_loss {m β δ : ℝ} (hm : 2 ≤ m) (hβ : β ≤ m)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ (m ^ 8)⁻¹) :
    β * δ ≤ 1 / 100 := by
  have hm₀ : 0 < m := by linarith
  apply (mul_le_mul hβ hsmall hδ hm₀.le).trans
  rw [mul_inv_le_iff₀ (by positivity : 0 < m ^ 8), pow_succ]
  have h7 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm 7
  linarith only [mul_le_mul_of_nonneg_right h7 hm₀.le, hm₀]

/-- An explicit common bound for the equation losses in x_bound and
y_net (the latter loses one fewer row). -/
theorem overhead {e : ℕ} {β : ℝ} (he : 1 ≤ e) (hβ : 3 / 100 * (e : ℝ) ≤ β) :
    (3 * (e : ℝ) + 3) * (β + 1) ≤ 206 * e * β := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hβ' : 3 / 100 ≤ β := by linarith only [hβ, he']
  calc
    _ ≤ (6 * (e : ℝ)) * (103 / 3 * β) :=
      mul_le_mul (by linarith only [he']) (by linarith only [hβ'])
        (by linarith only [hβ']) (by positivity)
    _ = _ := by ring

/-- After subtracting the factor D ^ m in the x case, where log_W D = β - ae. -/
theorem x_net {m e : ℕ} {β V P : ℝ} (he : 1 ≤ e) (hβ : 3 / 100 * (e : ℝ) ≤ β)
    (h : (m : ℝ) * (β + 3 / 100) - (3 * (e : ℝ) + 3) * (β + 1) ≤ V + P) :
    3 / 100 * e * m + 3 / 100 * m - 206 * e * β ≤
      V + P - m * (β - 3 / 100 * e) := by
  linarith only [h, overhead he hβ]

end SmoothedSDP.Savings

