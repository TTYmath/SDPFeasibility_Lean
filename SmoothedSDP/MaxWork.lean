import SmoothedSDP.RealizedPrecision
import SmoothedSDP.WeakLength

/-!
# Comparing the largest face estimate with a dyadic tolerance

The scan keeps an original rational entry at each step. The work model
allows a signed comparison by integer cross multiplication and copying
the selected entry to cost at most the sum of the operand lengths plus
one, raised to the power h+1. The final two charges cover constructing
the dyadic threshold, taking absolute value and performing the test.
The results below are bounds in this arithmetic model.
-/

namespace SmoothedSDP
open Finset

theorem tolerance_size (k : ℕ) : ratBinarySize (tolerance k) = 2 * k + 7 := by
  have h : tolerance k = ((↑(2 ^ k : ℕ) : ℚ))⁻¹ := by simp [tolerance]
  rw [h, ratBinarySize, Rat.num_inv, Rat.den_inv]
  have hp : 0 < (↑(2 ^ k : ℕ) : ℤ) := by positivity
  rw [Rat.num_natCast, Rat.den_natCast, if_neg hp.ne', Int.sign_eq_one_of_pos hp,
    Int.natAbs_natCast, Nat.size_pow]
  change 3 + 2 * 1 + 2 * (k + 1) = _
  omega

theorem ratBinarySize_abs (q : ℚ) : ratBinarySize |q| = ratBinarySize q := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, ratBinarySize_neg]

def compareCharge (h : ℕ) (x y : ℚ) :=
  (ratBinarySize x + ratBinarySize y + 1) ^ (h + 1)

def scanFaces (h : ℕ) : List ℚ → Option ℚ × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let (r, c) := scanFaces h xs
    match r with
    | none => (some x, c + compareCharge h x x)
    | some y => (some (if x.num * y.den ≤ y.num * x.den then y else x),
        c + compareCharge h x y)

theorem scanFaces_eq (h : ℕ) (xs : List ℚ) : (scanFaces h xs).1 = xs.max? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scanFaces, List.max?_cons, ← ih]
    rcases scanFaces h xs with ⟨_ | y, c⟩
    · rfl
    · simp only [Option.elim_some, ← Rat.le_iff, max_def]

def compareFaces (h k : ℕ) (xs : List ℚ) : Option (ℚ × Bool) × ℕ :=
  let (r, c) := scanFaces h xs
  match r with
  | none => (none, c)
  | some q =>
    let t := tolerance k
    (some (q, decide (t.num * |q|.den < |q|.num * t.den)), c + 2 * compareCharge h |q| t)

private theorem scanFaces_bound (h R : ℕ) {xs : List ℚ}
    (he : ∀ x ∈ xs, ratBinarySize x ≤ R) :
    (scanFaces h xs).2 ≤ xs.length * (2 * R + 1) ^ (h + 1) := by
  induction xs with
  | nil => simp [scanFaces]
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have ht : ∀ y ∈ xs, ratBinarySize y ≤ R := fun y hy => he y (List.mem_cons_of_mem _ hy)
    have hi := ih ht
    rw [scanFaces, List.length_cons, Nat.succ_mul]
    generalize hr : scanFaces h xs = pair at hi ⊢
    rcases pair with ⟨r, c⟩
    cases r with
    | none => exact Nat.add_le_add hi (Nat.pow_le_pow_left (by omega) _)
    | some y =>
      have hm := scanFaces_eq h xs
      rw [hr] at hm
      have hy := ht y (List.max?_mem hm.symm)
      exact Nat.add_le_add hi (Nat.pow_le_pow_left (by omega) _)

variable {ι : Type} [Fintype ι]

def maxWork (h : ℕ) (est : ι → ℚ) (k : ℕ) : ℕ :=
  (Fintype.card ι + 2) *
    (2 * univ.sup (fun i => ratBinarySize (est i)) + ratBinarySize (tolerance k) + 1) ^ (h + 1)

theorem faceEstimate_scan [Nonempty ι] (est : ι → ℚ) {is : List ι} (hc : ∀ i, i ∈ is) :
    (is.map est).max? = some (faceEstimate est) := by
  apply List.max?_eq_some_iff.mpr
  constructor
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty est
    exact List.mem_map.mpr ⟨i, hc i, hi.symm⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact le_sup' est (mem_univ i)

theorem maxWork_correct [Nonempty ι] (h : ℕ) (est : ι → ℚ) (k : ℕ)
    {is : List ι} (hc : ∀ i, i ∈ is) (hn : is.Nodup) :
    (compareFaces h k (is.map est)).1 =
        some (faceEstimate est, decide (tolerance k < |faceEstimate est|)) ∧
      (compareFaces h k (is.map est)).2 ≤ maxWork h est k := by
  let R := univ.sup (fun i => ratBinarySize (est i))
  have hall (x : ℚ) (hx : x ∈ is.map est) : ratBinarySize x ≤ R := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact le_sup (f := fun i => ratBinarySize (est i)) (mem_univ i)
  have he := faceEstimate_scan est hc
  have hy := hall _ (List.max?_mem he)
  have hs := (scanFaces_eq h (is.map est)).trans he
  have hb := scanFaces_bound h R hall
  rw [List.length_map] at hb
  unfold compareFaces
  generalize scanFaces h (is.map est) = pair at hs hb ⊢
  rcases pair with ⟨r, c⟩
  change r = _ at hs
  subst r
  simp only [← Rat.lt_iff]
  refine ⟨trivial, ?_⟩
  change _ + 2 * compareCharge _ _ _ ≤ (Fintype.card ι + 2) *
    (2 * R + ratBinarySize (tolerance k) + 1) ^ (h + 1)
  rw [add_mul, compareCharge, ratBinarySize_abs]
  exact Nat.add_le_add (hb.trans (Nat.mul_le_mul hn.length_le_card
    (Nat.pow_le_pow_left (by omega) _))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

def maxExponent (h : ℕ) := 4 + (Weak.Lout h + 4) * (h + 1)

theorem maxWork_bound (h : ℕ) (est : ι → ℚ) (k : ℕ) {B : ℕ}
    (hB : 2 ≤ B) (hc : Fintype.card ι ≤ B ^ 3) (hk : k ≤ B)
    (he : ∀ i, ratBinarySize (est i) ≤ B ^ Weak.Lout h) :
    maxWork h est k ≤ B ^ maxExponent h := by
  have hle : B ≤ B ^ Weak.Lout h := Nat.le_self_pow (by unfold Weak.Lout; omega) _
  have hs : univ.sup (fun i => ratBinarySize (est i)) ≤ B ^ Weak.Lout h :=
    Finset.sup_le fun i _ => he i
  rw [maxWork, tolerance_size, maxExponent, pow_add B, pow_mul B]
  apply Nat.mul_le_mul
  · have h3 : B ≤ B ^ 3 := Nat.le_self_pow (by decide) _
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
    exact le_trans (b := B ^ 3 * 2) (by omega) (Nat.mul_le_mul_left _ hB)
  · apply Nat.pow_le_pow_left
    rw [pow_add]
    exact le_trans (b := B ^ Weak.Lout h * 2 ^ 4) (by omega)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _))

end SmoothedSDP
