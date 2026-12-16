import SmoothedSDP.DenseCode
import SmoothedSDP.HighArray

/-!
# Counting the draws whose realized input has fewer than ℓ bits

Such inputs have injective ℓ-bit encodings. The whole experiment has
W^(md) outcomes, so these draws have probability at most W^(-m) for
n ≥ 2. No probabilistic independence from the sign event is required.
-/
namespace SmoothedSDP.Binary
open Finset Lattice

variable {n m ℓ : ℕ}

def pad (l : List Bool) (k : ℕ) := l ++ List.replicate (k - l.length) false

theorem pad_length {l : List Bool} {k : ℕ} (h : l.length ≤ k) : (pad l k).length = k := by
  simp [pad,h]

def block (l : List Bool) (k : ℕ) (h : l.length ≤ k) (i : Fin k) :=
  (pad l k).get (i.cast (pad_length h).symm)

theorem recover_block (l : List Bool) (k : ℕ) (h : l.length ≤ k) :
    List.ofFn (block l k h) = pad l k := by
  apply List.ext_get
  · simp [pad_length h]
  · intro i hi hi'
    simp [block]

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)

def shortDraw (ℓ : ℕ) : Finset (Perturbation n m ℓ) :=
  univ.filter fun U => denseSize A₀ b (perturbedRat A U) < ℓ

theorem perturbed_inj : Function.Injective (perturbedRat (ℓ := ℓ) A) := by
  intro U V h
  funext i j
  induction j using Sym2.inductionOn with
  | _ a b =>
    have hh := congrFun (congrFun (congrFun h i) a) b
    simp only [perturbedRat, Matrix.of_apply, add_right_inj, Nat.cast_inj] at hh
    exact Fin.ext hh

theorem short_card (ℓ : ℕ) : (shortDraw A₀ b A ℓ).card ≤ 2 ^ ℓ := by
  let S := shortDraw A₀ b A ℓ
  let c (U : ↥S) := encode A₀ b (perturbedRat A U.val)
  have hc (U : ↥S) : (c U).length ≤ ℓ := by
    unfold c
    rw [encode_length]
    exact (Finset.mem_filter.mp U.property).2.le
  let f (U : ↥S) := block (c U) ℓ (hc U)
  have hi : Function.Injective f := by
    intro U V h
    have hp : pad (c U) ℓ = pad (c V) ℓ := by
      rw [← recover_block (c U) ℓ (hc U), ← recover_block (c V) ℓ (hc V)]
      exact congrArg List.ofFn h
    exact Subtype.ext (perturbed_inj A (encode_unique hp).1)
  simpa only [S,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective f hi

theorem short_probability [NeZero m] (hn : 2 ≤ n) (ℓ : ℕ) :
    prob (shortDraw A₀ b A ℓ) ≤ ((2 : ℝ) ^ ℓ) ^ (- (m : ℝ)) := by
  have hd : 2 ≤ triangleDim n := by
    have he : triangleDim n * 2 = (n + 1) * n := by
      rw [triangleDim, Sym2.card, Fintype.card_fin]
      simpa using (Nat.add_one_mul_choose_eq n 1).symm
    nlinarith
  have hmd : 1 + m ≤ m * triangleDim n := by nlinarith [NeZero.pos m]
  unfold prob
  rw [card_perturbation,Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hc : ((shortDraw A₀ b A ℓ).card : ℝ) ≤ 2 ^ ℓ :=
    by exact_mod_cast short_card A₀ b A ℓ
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)

end SmoothedSDP.Binary
