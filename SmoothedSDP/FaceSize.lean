import SmoothedSDP.FaceRadius
import SmoothedSDP.PerturbedSize
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exact rational scale for the bounded face problems

The maximum uses only the realized input. The original fixed coefficients
and the size of the random grid enter only in the length estimates.
-/

namespace SmoothedSDP
open Finset Matrix

variable {n m N ℓ : ℕ}
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

private def faceEntries : Finset ℚ :=
  insert 1 ((univ.image fun i => |b i|) ∪
    (univ.image fun p : Fin n × Fin n => |A₀ p.1 p.2|) ∪
    (univ.image fun p : Fin m × Fin n × Fin n => |X p.1 p.2.1 p.2.2|))

private theorem faceEntries_all (P : ℚ → Prop) :
    (∀ q ∈ faceEntries A₀ b X, P q) ↔
      P 1 ∧ (∀ i, P |b i|) ∧ (∀ i j, P |A₀ i j|) ∧ (∀ l i j, P |X l i j|) := by
  simp only [faceEntries, Finset.forall_mem_insert, Finset.forall_mem_union,
    Finset.forall_mem_image, and_assoc]
  simp

/-- The exact common bound in the manuscript, computed over rationals. -/
def faceC : ℚ := (faceEntries A₀ b X).max' ⟨1, mem_insert_self _ _⟩

/-- Objective scale for all primal and dual faces of the same input. -/
def faceD : ℚ := 4 * n * ((m : ℚ) + 1) * faceC A₀ b X

theorem faceD_cast : (faceD A₀ b X : ℝ) = faceBound n m (faceC A₀ b X : ℝ) := by
  simp [faceD, faceBound]

theorem faceC_spec :
    1 ≤ (faceC A₀ b X : ℝ) ∧
      (∀ i, |(b i : ℝ)| ≤ (faceC A₀ b X : ℝ)) ∧
      (∀ i j, |(A₀ i j : ℝ)| ≤ (faceC A₀ b X : ℝ)) ∧
      (∀ l i j, |(X l i j : ℝ)| ≤ (faceC A₀ b X : ℝ)) := by
  have h := (faceEntries_all A₀ b X (fun q => (q : ℝ) ≤ (faceC A₀ b X : ℝ))).mp
    (fun q hq => Rat.cast_le.mpr (le_max' _ _ hq))
  simpa only [Rat.cast_one, Rat.cast_abs] using h

private theorem face_abs_bounded {q : ℚ} (h : BoundedRational N (q : ℝ)) :
    BoundedRational N ((|q| : ℚ) : ℝ) := by
  obtain ⟨z, d, hd, hdN, hz, he⟩ := h
  refine ⟨|z|, d, hd, hdN, by rwa [abs_abs], ?_⟩
  rw [Rat.cast_abs, Int.cast_abs, ← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

theorem faceC_bounded (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : denseSize A₀ b X ≤ N) :
    BoundedRational N (faceC A₀ b X : ℝ) := by
  obtain ⟨_, _, _, h₀, hX, hb⟩ := gridSize_bounds A₀ b X (ℓ := 0) hn hm
    (by simpa [gridSize] using hs : gridSize A₀ b X 0 ≤ N)
  apply (faceEntries_all A₀ b X (fun q => BoundedRational N (q : ℝ))).mpr _ _
    (max'_mem _ _)
  refine ⟨?_, fun i => face_abs_bounded (hb i), fun i j => face_abs_bounded (h₀ i j),
    fun l i j => face_abs_bounded (hX l i j)⟩
  exact ⟨1, 1, by decide, Nat.one_le_two_pow, by simpa using
    (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := N)), by simp⟩

theorem faceD_bounded (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : denseSize A₀ b X ≤ N) :
    BoundedRational (3 * N + 2) (faceD A₀ b X : ℝ) := by
  obtain ⟨hnN, hmN, _⟩ := gridSize_bounds A₀ b X (ℓ := 0) hn hm
    (by simpa [gridSize] using hs : gridSize A₀ b X 0 ≤ N)
  obtain ⟨z, d, hd, hdN, hz, he⟩ := faceC_bounded A₀ b X hn hm hs
  let a := 4 * n * (m + 1)
  have ha : a ≤ 2 ^ (N + N + 2) := by
    calc
      _ ≤ 4 * 2 ^ N * 2 ^ N := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hnN.trans Nat.lt_two_pow_self.le))
        (Nat.succ_le_of_lt (hmN.trans_lt Nat.lt_two_pow_self))
      _ = _ := by rw [pow_add _ _ 2, pow_add]; ring
  refine ⟨(a : ℤ) * z, d, hd, hdN.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    refine (mul_le_mul (by exact_mod_cast ha : (a : ℤ) ≤ (2 : ℤ) ^ (N + N + 2))
      hz (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, show N + N + 2 + N = 3 * N + 2 by omega]
  · rw [faceD_cast, faceBound, Int.cast_mul, Int.cast_natCast, ← he]
    simp only [a, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring


theorem faceD_dense (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : denseSize A₀ b X ≤ N) :
    1 ≤ (faceD A₀ b X : ℝ) ∧
    (faceD A₀ b X : ℝ) ≤ 2 ^ (3 * N + 2) ∧
    Real.logb 2 (faceD A₀ b X : ℝ) ≤ 3 * (N : ℝ) + 2 ∧
    ratBinarySize (faceD A₀ b X) ≤ 3 + 4 * (3 * N + 3) := by
  haveI : NeZero n := ⟨by omega⟩
  have h₁ : 1 ≤ (faceD A₀ b X : ℝ) := by
    rw [faceD_cast]
    exact (by simp : (1 : ℝ) ≤ m + 1).trans (faceBound_dim n m (faceC_spec A₀ b X).1)
  have h := faceD_bounded A₀ b X hn hm hs
  have hD := (le_abs_self _).trans h.abs_le
  refine ⟨h₁, hD, ?_, ?_⟩
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le h₁)]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (show (faceD A₀ b X : ℝ) ≤ (2 : ℝ) ^ ((3 * N + 2 : ℕ) : ℝ) by
        rw [Real.rpow_natCast]; exact hD)
  · obtain ⟨hz, hd⟩ := (boundedRational_cast_iff _).mp h
    have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (3 * N + 2))
    have hnum := Nat.size_le.mpr (hz.trans_lt hp)
    have hden := Nat.size_le.mpr (hd.trans_lt hp)
    unfold ratBinarySize
    omega

/-- Uniform length estimates for every realization of the grid. -/
theorem faceD_grid (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : gridSize A₀ b X ℓ ≤ N)
    (U : Perturbation n m ℓ) :
    let D := faceD A₀ b (perturbedRat X U)
    1 ≤ (D : ℝ) ∧ (D : ℝ) ≤ 2 ^ (12 * N + 2) ∧
    Real.logb 2 (D : ℝ) ≤ 12 * (N : ℝ) + 2 ∧
    ratBinarySize D ≤ 3 + 4 * (12 * N + 3) := by
  have h := faceD_dense A₀ b (perturbedRat X U) hn hm
    ((perturbed_denseSize A₀ b X U).trans (Nat.mul_le_mul_left 4 hs))
  simpa only [← mul_assoc, Nat.cast_mul, Nat.cast_ofNat, show 3 * 4 = (12 : ℕ) by decide,
    show 3 * 4 = (12 : ℝ) by norm_num] using h



/-- The primal and dual balls use the very same rational scale. -/
theorem rational_face_radii [NeZero n]
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    let D := (faceD A₀ b X : ℝ)
    let A := fun i => (X i).map (Rat.cast : ℚ → ℝ)
    let B := A₀.map (Rat.cast : ℚ → ℝ)
    let c := fun i => (b i : ℝ)
    (∀ f : PrimalFace m,
      Metric.closedBall (primalCenter D f) (1 / 4) ⊆ primalFaceDomain A c D f ∧
      primalFaceDomain A c D f ⊆ Metric.closedBall (primalCenter D f) (5 * D)) ∧
    (∀ f : DualFace m,
      Metric.closedBall (dualCenter D f) (1 / 4) ⊆ dualFaceDomain A B D f ∧
      dualFaceDomain A B D f ⊆ Metric.closedBall (dualCenter D f) (5 * D)) := by
  rw [faceD_cast]
  obtain ⟨hc, hb, hf, hx⟩ := faceC_spec A₀ b X
  exact ⟨primal_face_radii hX (fun i => (b i : ℝ)) hc hx hb,
    dual_face_radii hX h₀ hc hx hf⟩

/-- Both ball inclusions directly on the realized real matrices. -/
theorem grid_face_radii [NeZero n]
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian) (U : Perturbation n m ℓ) :
    let D := (faceD A₀ b (perturbedRat X U) : ℝ)
    let A := perturbed (fun i => (X i).map (Rat.cast : ℚ → ℝ)) U
    let B := A₀.map (Rat.cast : ℚ → ℝ)
    let c := fun i => (b i : ℝ)
    (∀ f : PrimalFace m,
      Metric.closedBall (primalCenter D f) (1 / 4) ⊆ primalFaceDomain A c D f ∧
      primalFaceDomain A c D f ⊆ Metric.closedBall (primalCenter D f) (5 * D)) ∧
    (∀ f : DualFace m,
      Metric.closedBall (dualCenter D f) (1 / 4) ⊆ dualFaceDomain A B D f ∧
      dualFaceDomain A B D f ⊆ Metric.closedBall (dualCenter D f) (5 * D)) := by
  rw [← cast_perturbedRat]
  refine rational_face_radii A₀ b (perturbedRat X U) h₀ ?_
  intro i
  rw [congrFun (cast_perturbedRat X U) i]
  exact symmetric hX U i

end SmoothedSDP
