import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoding integer translations

The local collision argument in the appendix "Counting by integer translations".
All dimensions are arbitrary. The results concern a fixed history and record.
We use the grid width k as the unit of length in the error bounds:
k = H ^ (-14)/q, r = k/H ^ 11, the digit spacing is H ^ 100 k².
-/

noncomputable section
namespace SmoothedSDP.Translation

open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pairing with a translated matrix. B represents the rounding error plus the
sum of all later translations. The first argument of each inner product
is the test point, so the matrix is H ^ 90 (c fᵀ - e gᵀ) + t e fᵀ + B. -/
def pairing (H : ℝ) (e c : E) (f g : F) (t : ℝ)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (x : E) (y : F) : ℝ :=
  H ^ 90 * (⟪x, c⟫ * ⟪y, f⟫ - ⟪x, e⟫ * ⟪y, g⟫) + t * ⟪x, e⟫ * ⟪y, f⟫ + B x y

/-- Two one-sided error estimates suffice. No estimate on the full
operator norm applied to a difference of points is needed. -/
def Controlled (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (a : E) (b : F) (db da : ℝ) : Prop :=
  (∀ p, |B p b| ≤ db * ‖p‖) ∧ (∀ z, |B a z| ≤ da * ‖z‖)

private theorem residual {a a' : E} {b b' : F} {db da : ℝ}
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (h : Controlled B a b db da) :
    B a' b - B a b' ≤ db * ‖a - a'‖ + da * ‖b - b'‖ := by
  have h₁ := (abs_le.mp (h.1 (a - a'))).1
  have h₂ := (abs_le.mp (h.2 (b - b'))).2
  rw [map_sub, LinearMap.sub_apply] at h₁
  rw [map_sub] at h₂
  linarith

/-- The error inequality (tr-errors) follows from the normalized
cross inequalities (tr-decode). In particular the digits cancel. -/
theorem error_bound {a a' c c' e : E} {b b' g g' f : F}
    {H ε t t' db da : ℝ} {B B' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (ha : ⟪a, e⟫ = 1) (ha' : ⟪a', e⟫ = 1)
    (hb : ⟪b, f⟫ = 1) (hb' : ⟪b', f⟫ = 1)
    (hB : Controlled B a b db da) (hB' : Controlled B' a' b' db da)
    (lo : -ε ≤ pairing H e c f g t B a' b - pairing H e c' f g' t' B' a' b)
    (hi : pairing H e c f g t B a b' - pairing H e c' f g' t' B' a b' ≤ ε) :
    H ^ 90 * (⟪a - a', c - c'⟫ + ⟪b - b', g - g'⟫) ≤
      2 * ε + 2 * (db * ‖a - a'‖ + da * ‖b - b'‖) := by
  have h₁ := residual (a' := a') (b' := b') hB
  have h₂ := residual (a' := a) (b' := b) hB'
  rw [norm_sub_rev a' a, norm_sub_rev b' b] at h₂
  simp only [pairing, ha, ha', hb, hb', mul_one, one_mul, inner_sub_left,
    inner_sub_right] at lo hi ⊢
  linarith only [lo, hi, h₁, h₂]

/-- When the lattice centers differ, the error in their displacement
is at most half their distance. -/
private theorem separated_lattice {p d : E} {H k : ℝ}
    (hH : 32 ≤ H) (hk : 0 < k) (herr : H ^ 11 * ‖p - d‖ ≤ 2 * k)
    (hgap : H ^ 11 * k ≤ ‖d‖) :
    k ^ 2 ≤ H * ⟪p, d⟫ ∧ H ^ 10 * k * ‖p‖ ≤ 3 * ⟪p, d⟫ := by
  have hH₁ : 1 ≤ H := by linarith
  have hpow : 32 ≤ H ^ 11 :=
    hH.trans (by simpa using (pow_le_pow_right₀ hH₁ (show 1 ≤ (11 : ℕ) by decide)))
  have hfar : 32 * k ≤ ‖d‖ := (mul_le_mul_of_nonneg_right hpow hk.le).trans hgap
  have hclose : 32 * ‖p - d‖ ≤ 2 * k :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans herr
  have hhalf : ‖p - d‖ ≤ ‖d‖ / 2 := by linarith
  have hpair := (abs_le.mp (abs_real_inner_le_norm (p - d) d)).1
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hpair
  have hsq : ‖d‖ ^ 2 ≤ 2 * ⟪p, d⟫ := by
    nlinarith only [hpair, mul_le_mul_of_nonneg_right hhalf (norm_nonneg d)]
  have hpos : 0 ≤ ⟪p, d⟫ := by linarith [sq_nonneg ‖d‖]
  constructor
  · calc
      k ^ 2 ≤ ‖d‖ ^ 2 := by gcongr; linarith
      _ ≤ 2 * ⟪p, d⟫ := hsq
      _ ≤ H * ⟪p, d⟫ := by gcongr; linarith
  · have hd : H ^ 10 * k ≤ ‖d‖ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (by decide : 10 ≤ 11)) hk.le).trans hgap
    have hp : ‖p‖ ≤ 3 * ‖d‖ / 2 := by linarith [norm_sub_norm_le p d]
    calc
      H ^ 10 * k * ‖p‖ ≤ ‖d‖ * (3 * ‖d‖ / 2) :=
        mul_le_mul hd hp (norm_nonneg _) (norm_nonneg _)
      _ ≤ 3 * ⟪p, d⟫ := by linarith only [hsq]

/-- Two consequences of separation of the grid cells and of discarding
points too close to the boundary, plus the error in their displacement. -/
def Grid (H k : ℝ) (b b' g g' : F) : Prop :=
  k * ‖g - g'‖ ≤ H * ⟪b - b', g - g'⟫ ∧
  (g ≠ g' → k ^ 2 ≤ H * ⟪b - b', g - g'⟫) ∧
  ‖(b - b') - (g - g')‖ ≤ H * k

private theorem grid_scalar {H k b b' g g' : ℝ} (hH : 0 < H) (hk : 0 < k)
    (h : H * |b - g| ≤ H * k / 2 - k)
    (h' : H * |b' - g'| ≤ H * k / 2 - k)
    (hg : g ≠ g' → k ≤ |g - g'|) :
    k * |g - g'| ≤ H * ((b - b') * (g - g')) := by
  have he : H * |(b - b') - (g - g')| ≤ H * k - 2 * k := by
    rw [show (b - b') - (g - g') = (b - g) - (b' - g') by ring]
    linarith only [h, h', mul_le_mul_of_nonneg_left (abs_sub (b - g) (b' - g')) hH.le]
  by_cases hgg : g = g'
  · simp [hgg]
  have he' : H * |(b - b') - (g - g')| ≤ H * |g - g'| - 2 * k :=
    he.trans (sub_le_sub (mul_le_mul_of_nonneg_left (hg hgg) hH.le) le_rfl)
  have he'' := mul_le_mul_of_nonneg_right he' (abs_nonneg (g - g'))
  rw [mul_assoc, ← abs_mul, sub_mul (H * |g - g'|), mul_assoc H, ← sq |g - g'|, sq_abs] at he''
  linarith only [he'', mul_nonneg hk.le (abs_nonneg (g - g')),
    mul_le_mul_of_nonneg_left (neg_le_abs ((b - b' - (g - g')) * (g - g'))) hH.le]

private theorem norm_le_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)

/-- The grid estimates hold for a shifted grid of width k, after
discarding the k/H strips at the boundary of each cell. -/
theorem grid_of_cells {ι : Type*} [Fintype ι] {b b' g g' : EuclideanSpace ℝ ι}
    {H k : ℝ} (hH : 0 < H) (hk : 0 < k) (hd : (Fintype.card ι : ℝ) ≤ H)
    (h : ∀ i, H * |b i - g i| ≤ H * k / 2 - k)
    (h' : ∀ i, H * |b' i - g' i| ≤ H * k / 2 - k)
    (hg : ∀ i, g i ≠ g' i → k ≤ |g i - g' i|) :
    Grid H k b b' g g' := by
  have aux : k * (∑ i, |g i - g' i|) ≤ H * ⟪b - b', g - g'⟫ := by
    simp only [PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => grid_scalar hH hk (h i) (h' i) (hg i))
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ aux
    simpa using (mul_le_mul_of_nonneg_left (norm_le_sum (g - g')) hk.le)
  · intro hne
    have hdif : ∃ i, g i ≠ g' i := by
      by_contra! hall
      exact hne (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hdif
    have hi' : k ≤ ∑ j, |g j - g' j| :=
      (hg i hi).trans (Finset.single_le_sum (f := fun j => |g j - g' j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hi' hk.le).trans aux
  · apply (norm_le_sum _).trans
    calc
      _ ≤ ∑ _ : ι, k := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [PiLp.sub_apply]
        rw [show (b i - b' i) - (g i - g' i) = (b i - g i) - (b' i - g' i) by ring]
        apply (abs_sub _ _).trans
        apply le_of_mul_le_mul_left _ hH
        linarith only [h i, h' i, hk]
      _ ≤ H * k := by simpa using (mul_le_mul_of_nonneg_right hd hk.le)

/-- Consequences of a change in at least one center. These estimates
replace the intermediate square-root bound in the draft. -/
theorem changed_centers {a a' c c' : E} {b b' g g' : F} {H k : ℝ}
    (hH : 32 ≤ H) (hk : 0 < k)
    (hc : H ^ 11 * ‖a - c‖ ≤ k) (hc' : H ^ 11 * ‖a' - c'‖ ≤ k)
    (hgap : c ≠ c' → H ^ 11 * k ≤ ‖c - c'‖)
    (hg : Grid H k b b' g g') (hchange : ¬ (c = c' ∧ g = g')) :
    let A := ⟪a - a', c - c'⟫ + ⟪b - b', g - g'⟫
    k ^ 2 ≤ H * A ∧ H ^ 10 * k * ‖a - a'‖ ≤ 3 * A ∧ k * ‖b - b'‖ ≤ 2 * H ^ 2 * A := by
  intro A
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ : 0 < H := by linarith
  have herr : H ^ 11 * ‖(a - a') - (c - c')‖ ≤ 2 * k := by
    rw [show a - a' - (c - c') = a - c - (a' - c') by abel]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ H ^ 11)).trans
    linarith only [hc, hc']
  have hG : 0 ≤ ⟪b - b', g - g'⟫ := by
    apply nonneg_of_mul_nonneg_right _ hH₀
    exact (mul_nonneg hk.le (norm_nonneg _)).trans hg.1
  have haux : k ^ 2 ≤ H * A ∧ H ^ 10 * k * ‖a - a'‖ ≤ 3 * A ∧
      ⟪b - b', g - g'⟫ ≤ A := by
    by_cases heq : c = c'
    · have hgg : g ≠ g' := fun h => hchange ⟨heq, h⟩
      have he : A = ⟪b - b', g - g'⟫ := by simp [A, heq]
      rw [heq, sub_self, sub_zero] at herr
      have hA : k ^ 2 ≤ H * A := by rw [he]; exact hg.2.1 hgg
      refine ⟨hA, ?_, he.ge⟩
      apply le_of_mul_le_mul_left _ hH₀
      linarith only [hA, mul_le_mul_of_nonneg_left herr hk.le, sq_nonneg k]
    · obtain ⟨h₁, h₂⟩ := separated_lattice hH hk herr (hgap heq)
      have hC : 0 ≤ ⟪a - a', c - c'⟫ :=
        nonneg_of_mul_nonneg_right ((sq_nonneg k).trans h₁) hH₀
      unfold A
      refine ⟨?_, ?_, ?_⟩
      · exact h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) hH₀.le)
      · linarith only [hG, h₂]
      · exact le_add_of_nonneg_left hC
  obtain ⟨hA, hp, hGA⟩ := haux
  have hA₀ : 0 ≤ A := hG.trans hGA
  refine ⟨hA, hp, ?_⟩
  have hz : ‖b - b'‖ ≤ ‖g - g'‖ + H * k := by
    linarith only [norm_sub_norm_le (b - b') (g - g'), hg.2.2]
  have hδ : k * ‖g - g'‖ ≤ H * A :=
    hg.1.trans (mul_le_mul_of_nonneg_left hGA hH₀.le)
  have hHA : H * A ≤ H ^ 2 * A :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hH₁]) hA₀
  linarith only [mul_le_mul_of_nonneg_left hz hk.le, hδ, hHA, mul_le_mul_of_nonneg_left hA hH₀.le]

private theorem incompatible {H k A ε p z : ℝ} (hH : 32 ≤ H) (hk : 0 < k)
    (hε : ε ≤ H ^ 88 * k ^ 2) (hA : k ^ 2 ≤ H * A)
    (hp : H ^ 10 * k * p ≤ 3 * A) (hz : k * z ≤ 2 * H ^ 2 * A)
    (hub : H ^ 90 * A ≤ 2 * ε + 2 * (2 * H ^ 97 * k * p + 2 * H ^ 86 * k * z)) :
    False := by
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ : 0 < H := by linarith
  have hA₀ : 0 < A := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hA) hH₀.le
  have hε' : ε ≤ H ^ 89 * A := by
    apply hε.trans
    exact (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ H ^ 88)).trans_eq (by ring)
  have hp' : H ^ 97 * k * p ≤ 3 * (H ^ 89 * A) := by
    calc
      _ = H ^ 87 * (H ^ 10 * k * p) := by ring
      _ ≤ H ^ 87 * (3 * A) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ H ^ 89 * (3 * A) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (by decide)) (by positivity)
      _ = _ := by ring
  have hz' : H ^ 86 * k * z ≤ 2 * (H ^ 89 * A) := by
    calc
      _ = H ^ 86 * (k * z) := by ring
      _ ≤ H ^ 86 * (2 * H ^ 2 * A) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = H ^ 88 * (2 * A) := by ring
      _ ≤ H ^ 89 * (2 * A) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (by decide)) (by positivity)
      _ = _ := by ring
  have hlt : 22 * (H ^ 89 * A) < H ^ 90 * A := by
    rw [show H ^ 90 * A = H * (H ^ 89 * A) by ring]
    exact mul_lt_mul_of_pos_right (by linarith only [hH]) (by positivity)
  linarith only [hε', hp', hz', hlt, hub]

/-- With one unit equal to H ^ 72/q², a strict sub-unit bound forces
equality of the integer digit indices. -/
theorem digit_eq {s : ℝ} (hs : 0 < s) {j j' : ℤ}
    (h : |s * j - s * j'| < s) : j = j' := by
  by_contra hne
  have lower : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  rw [← mul_sub, abs_mul, abs_of_pos hs] at h
  exact h.not_ge (by simpa using (mul_le_mul_of_nonneg_left lower hs.le))

/-- Data at one step of a collision, including the normalized cross inequalities,
the lattice spacing, the grid conditions and the error bounds.

The constants here are explicit. With all polynomial factors bounded by H,
the two one-sided bounds of (tr-errors), before doubling, are at most
H (H ^ 74 + H ^ 96) k and H (H ^ 74 + H ^ 85) k, respectively.
The mixed errors when the centers agree are at most
H (H ^ 90 + H ^ 85) k² per input. -/
structure Collision (c c' : E) (g g' : F) (j j' : ℤ) where
  a : E
  a' : E
  e : E
  b : F
  b' : F
  f : F
  H : ℝ
  k : ℝ
  ε : ℝ
  B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ
  B' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ
  (hH : 32 ≤ H)
  (hk : 0 < k)
  (hε : ε ≤ H ^ 88 * k ^ 2)
  (ha : ⟪a, e⟫ = 1)
  (ha' : ⟪a', e⟫ = 1)
  (hb : ⟪b, f⟫ = 1)
  (hb' : ⟪b', f⟫ = 1)
  (hc : H ^ 11 * ‖a - c‖ ≤ k)
  (hc' : H ^ 11 * ‖a' - c'‖ ≤ k)
  (hgap : c ≠ c' → H ^ 11 * k ≤ ‖c - c'‖)
  (hg : Grid H k b b' g g')
  (hB : Controlled B a b (2 * H ^ 97 * k) (2 * H ^ 86 * k))
  (hB' : Controlled B' a' b' (2 * H ^ 97 * k) (2 * H ^ 86 * k))
  (hmix : c = c' → g = g' →
      |B a' b - B' a' b| ≤ 4 * H ^ 91 * k ^ 2 ∧ |B a b' - B' a b'| ≤ 4 * H ^ 91 * k ^ 2)
  (lo : -ε ≤ pairing H e c f g (H ^ 100 * k ^ 2 * j) B a' b -
        pairing H e c' f g' (H ^ 100 * k ^ 2 * j') B' a' b)
  (hi : pairing H e c f g (H ^ 100 * k ^ 2 * j) B a b' -
        pairing H e c' f g' (H ^ 100 * k ^ 2 * j') B' a b' ≤ ε)

/-- One-step recovery of both centers and the digit. -/
theorem recover {c c' : E} {g g' : F} {j j' : ℤ} (w : Collision c c' g g' j j') :
    c = c' ∧ g = g' ∧ j = j' := by
  obtain ⟨a, a', e, b, b', f, H, k, ε, B, B', hH, hk, hε, ha, ha', hb, hb', hc, hc',
    hgap, hg, hB, hB', hmix, lo, hi⟩ := w
  have hcent : c = c' ∧ g = g' := by
    by_contra hchange
    obtain ⟨hA, hp, hz⟩ := changed_centers hH hk hc hc' hgap hg hchange
    exact incompatible hH hk hε hA hp hz (error_bound ha ha' hb hb' hB hB' lo hi)
  obtain ⟨rfl, rfl⟩ := hcent
  refine ⟨rfl, rfl, ?_⟩
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ : 0 < H := by linarith
  have htol : ε + 4 * H ^ 91 * k ^ 2 < H ^ 100 * k ^ 2 := by
    calc
      _ ≤ 5 * (H ^ 91 * k ^ 2) := by
        have hle := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (by decide : 88 ≤ 91))
          (sq_nonneg k)
        linarith only [hε, hle]
      _ < H * (H ^ 91 * k ^ 2) := mul_lt_mul_of_pos_right (by linarith only [hH]) (by positivity)
      _ = H ^ 92 * k ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (by decide)) (sq_nonneg k)
  have h₁ := (abs_le.mp (hmix rfl rfl).1).2
  have h₂ := (abs_le.mp (hmix rfl rfl).2).1
  simp only [pairing, ha, ha', hb, hb', mul_one, one_mul] at lo hi
  apply digit_eq (s := H ^ 100 * k ^ 2) (by positivity)
  rw [abs_lt]
  constructor
  · linarith only [lo, h₁, htol]
  · linarith only [hi, h₂, htol]

/-- Fixed-record counting. The centers depend on the input and the total
translation depends only on the centers and digits. The spaces can vary
with the step, in particular to allow exchange of the two sides.

The key hypothesis is local: given equality of the outputs and agreement
of the earlier steps, the current step satisfies the estimates above. -/
theorem record_bound {Ω V : Type*} [Fintype Ω] [AddCommGroup V] {s : ℕ}
    {X Y : Fin s → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    (d : Fin s → ℕ) (base : Ω → V) (hbase : Function.Injective base)
    (c : Ω → ∀ i, X i) (g : Ω → ∀ i, Y i)
    (shift : (∀ i, X i) → (∀ i, Y i) → (∀ i, Fin (d i)) → V)
    (G : Finset V)
    (hmem : ∀ u j, base u + shift (c u) (g u) j ∈ G)
    (hstep : ∀ u v j l, base u + shift (c u) (g u) j = base v + shift (c v) (g v) l →
      ∀ i : Fin s, (∀ r < i, c u r = c v r ∧ g u r = g v r ∧ j r = l r) →
      Nonempty (Collision (c u i) (c v i) (g u i) (g v i) (j i).val (l i).val)) :
    Fintype.card Ω * (∏ i, d i) ≤ G.card := by
  let encode : Ω × (∀ i, Fin (d i)) → ↥G :=
    fun ⟨u, j⟩ => ⟨base u + shift (c u) (g u) j, hmem u j⟩
  have hinj : Function.Injective encode := by
    rintro ⟨u, j⟩ ⟨v, l⟩ huv
    have h : base u + shift (c u) (g u) j = base v + shift (c v) (g v) l :=
      congrArg Subtype.val huv
    have he : ∀ i, c u i = c v i ∧ g u i = g v i ∧ j i = l i := by
      intro i
      induction i using (wellFounded_lt (α := Fin s)).induction with
      | h i ih =>
        obtain ⟨w⟩ := hstep u v j l h i ih
        obtain ⟨hc, hg, hj⟩ := recover w
        exact ⟨hc, hg, Fin.ext (Int.natCast_inj.mp hj)⟩
    have hc : c u = c v := funext fun i => (he i).1
    have hg : g u = g v := funext fun i => (he i).2.1
    have hj : j = l := funext fun i => (he i).2.2
    rw [hc, hg, hj] at h
    exact Prod.ext (hbase (add_right_cancel h)) hj
  simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective encode hinj

open Finset

/-- At the stopping time, the product of the extracted factors is large
enough to pay for half the target exponent. Here x denotes ξm. -/
theorem stopping {s : ℕ} {H W x : ℝ} (hW : 1 < W)
    (hH : H = W ^ (1 / 100 : ℝ)) (q : Fin s → ℝ) (hq : ∀ i, 0 < q i)
    (hstop : x ≤ ∑ i, (Real.logb W (q i) + 18 / 100)) :
    W ^ (x / 2) ≤ ∏ i, (H ^ 9 * Real.sqrt (q i)) := by
  have hW₀ : 0 < W := by linarith
  apply (Real.rpow_le_rpow_of_exponent_le hW.le
    (div_le_div_of_nonneg_right hstop (by norm_num : (0 : ℝ) ≤ 2))).trans
  rw [Finset.sum_div, Real.rpow_sum_of_pos hW₀]
  apply le_of_eq
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [show (Real.logb W (q i) + 18 / 100) / 2 =
    1 / 100 * (↑(9 : ℕ) : ℝ) + Real.logb W (q i) * (1 / 2) by norm_num; ring,
    Real.rpow_add hW₀, Real.rpow_mul_natCast hW₀.le, Real.rpow_mul hW₀.le,
    Real.rpow_logb hW₀ hW.ne' (hq i), Real.sqrt_eq_rpow, hH]

private theorem one_record {s : ℕ} {H W x p : ℝ} (hW : 1 < W)
    (hH : H = W ^ (1 / 100 : ℝ)) (q : Fin s → ℝ) (hq : ∀ i, 0 < q i)
    (hp : 0 ≤ p) (hstop : p ≠ 0 → x ≤ ∑ i, (Real.logb W (q i) + 18 / 100))
    (hcount : p * (∏ i, (H ^ 18 * (q i) ^ 2)) ≤ 2) :
    p ≤ 2 * W ^ (-(x / 2)) * ∏ i, (H ^ 9 * q i * Real.sqrt (q i))⁻¹ := by
  have hW₀ : 0 < W := by linarith
  have hH₀ : 0 < H := hH.symm ▸ Real.rpow_pos_of_pos hW₀ _
  have hprod : 0 < ∏ i, (H ^ 9 * q i * Real.sqrt (q i)) :=
    Finset.prod_pos (fun i _ => by have := hq i; positivity)
  rw [Finset.prod_inv_distrib, le_mul_inv_iff₀ hprod, Real.rpow_neg hW₀.le,
    le_mul_inv_iff₀ (Real.rpow_pos_of_pos hW₀ _)]
  by_cases he : p = 0
  · norm_num [he]
  calc
    _ ≤ p * (∏ i, (H ^ 9 * q i * Real.sqrt (q i))) * ∏ i, (H ^ 9 * Real.sqrt (q i)) :=
      mul_le_mul_of_nonneg_left (stopping hW hH q hq (hstop he)) (mul_nonneg hp hprod.le)
    _ = p * (∏ i, (H ^ 18 * (q i) ^ 2)) := by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => ?_)
      calc
        _ = H ^ 18 * q i * (Real.sqrt (q i)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hq i).le]; ring
    _ ≤ 2 := hcount

private theorem geometric (N : ℕ) :
    (∑ s ∈ range N, ((1 / 5 : ℝ) ^ (s + 1))) ≤ 1 / 4 := by
  have h := geom_sum_mul (1 / 5 : ℝ) (N + 1)
  rw [Finset.sum_range_succ', pow_zero] at h
  linarith only [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) (N + 1)]

/-- Sum the per-record estimates over all lengths up to N.
The alphabet labels each scale q and the pivot/orientation choices.
The quantity p s r is the retained mass of the record r of length s+1,
zero for invalid records. The cover hypothesis allows the loss of up
to half the inputs. The ratio is the sum over all single-step labels. -/
theorem record_tail {α : Type*} [Fintype α] {H W x total : ℝ} (N : ℕ)
    (hW : 1 < W) (hH : H = W ^ (1 / 100 : ℝ)) (hx : 0 ≤ x)
    (q : α → ℝ) (hq : ∀ a, 0 < q a)
    (ratio : (∑ a, (H ^ 9 * q a * Real.sqrt (q a))⁻¹) ≤ 1 / 5)
    (p : (s : ℕ) → (Fin (s + 1) → α) → ℝ)
    (hp : ∀ s r, 0 ≤ p s r)
    (hcover : total ≤ 2 * ∑ s ∈ range N, ∑ r, p s r)
    (hstop : ∀ s r, p s r ≠ 0 → x ≤ ∑ i, (Real.logb W (q (r i)) + 18 / 100))
    (hcount : ∀ s r, p s r * (∏ i, (H ^ 18 * (q (r i)) ^ 2)) ≤ 2) :
    total ≤ W ^ (-x / 360) := by
  have hW₀ : 0 < W := by linarith
  have hH₀ : 0 < H := hH.symm ▸ Real.rpow_pos_of_pos hW₀ _
  let w : α → ℝ := fun a => (H ^ 9 * q a * Real.sqrt (q a))⁻¹
  have hw : 0 ≤ ∑ a, w a := Finset.sum_nonneg (fun a _ => by
    have := hq a
    unfold w
    positivity)
  have hlen (s : ℕ) : ∑ r, p s r ≤ 2 * W ^ (-(x / 2)) * (1 / 5) ^ (s + 1) := by
    calc
      _ ≤ ∑ r : Fin (s + 1) → α, 2 * W ^ (-(x / 2)) * ∏ i, w (r i) :=
        Finset.sum_le_sum (fun r _ =>
          one_record hW hH (fun i => q (r i)) (fun i => hq _) (hp s r)
            (hstop s r) (hcount s r))
      _ = 2 * W ^ (-(x / 2)) * (∑ a, w a) ^ (s + 1) := by
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin (s + 1)) a => w a)]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw ratio _) (by positivity)
  have hsum := Finset.sum_le_sum (s := range N) (fun s _ => hlen s)
  rw [← Finset.mul_sum] at hsum
  have hhalf := hsum.trans (mul_le_mul_of_nonneg_left (geometric N)
    (by positivity : 0 ≤ 2 * W ^ (-(x / 2))))
  calc
    total ≤ W ^ (-(x / 2)) := by linarith only [hcover, hhalf]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hW.le (by linarith only [hx])

private theorem consecutive_roots {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hsq : y ^ 2 - x ^ 2 = 1) :
    (y ^ 2 * y)⁻¹ + 2 * y⁻¹ ≤ 2 * x⁻¹ := by
  have hy : 0 < y := hx.trans_le hxy
  have h : x ≤ 2 * y ^ 2 * (y - x) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < y + x)
    calc
      _ ≤ y * (y + y) := mul_le_mul hxy (add_le_add le_rfl hxy) (by positivity) hy.le
      _ = 2 * y ^ 2 * (y ^ 2 - x ^ 2) := by rw [hsq]; ring
      _ = _ := by ring
  field_simp
  linarith only [h]

private theorem pseries (Q : ℕ) :
    (∑ i ∈ range Q, (((i : ℝ) + 1) * Real.sqrt (i + 1))⁻¹) + 2 * (Real.sqrt Q)⁻¹ ≤ 3 := by
  induction Q with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    by_cases h : n = 0
    · subst n
      norm_num
    have hn : 0 < (n : ℝ) := by positivity
    have hh := consecutive_roots (Real.sqrt_pos_of_pos hn)
      (Real.sqrt_le_sqrt (show (n : ℝ) ≤ n + 1 by linarith))
      (by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hn.le]; ring)
    rw [Real.sq_sqrt (by positivity)] at hh
    linarith only [ih, hh]

/-- The ratio hypothesis of record_tail for scales 1 through Q with a
finite set ι of labels for each scale. This uses a finite telescoping bound
of 3 on the sum of q ^ (-3/2), independent of the size of the alphabet. -/
theorem label_ratio {ι : Type*} [Fintype ι] {H : ℝ} (Q : ℕ)
    (hH : 0 < H) (hsize : 15 * (Fintype.card ι : ℝ) ≤ H ^ 9) :
    (∑ a : ι × Fin Q,
      (H ^ 9 * ((a.2.val : ℝ) + 1) * Real.sqrt (a.2.val + 1))⁻¹) ≤ 1 / 5 := by
  have hq : (∑ i : Fin Q, (((i.val : ℝ) + 1) * Real.sqrt (i.val + 1))⁻¹) ≤ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) + 1) * Real.sqrt (i + 1))⁻¹)]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (Real.sqrt Q)⁻¹)).trans (pseries Q)
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _ : ι, (H ^ 9)⁻¹ * ∑ i : Fin Q, (((i.val : ℝ) + 1) * Real.sqrt (i.val + 1))⁻¹ := by
      simp only [mul_assoc, mul_inv, Finset.mul_sum]
    _ ≤ ∑ _ : ι, (H ^ 9)⁻¹ * 3 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left hq (by positivity))
    _ ≤ 1 / 5 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
        inv_mul_le_iff₀ (by positivity : 0 < H ^ 9)]
      linarith only [hsize]

end SmoothedSDP.Translation

