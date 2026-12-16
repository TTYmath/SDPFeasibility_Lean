import SmoothedSDP.QESize

/-!
# Charged array operations for the dual reduction

A table operation denotes a sweep over all its indices, with a fresh
array for the result. The charge for an elementary operation includes
local address and loop bookkeeping. Determinants are charged separately
for arbitrary square integer matrices. This is an operation cost model,
with no assumption about the cost of an SDP or of interpolation.
-/

noncomputable section
namespace SmoothedSDP.QE
open Finset MvPolynomial

variable {n m h : ℕ}

/-- External bit charges for an elementary arithmetic, input/output or
array operation at the given word length, and for integer determinants. -/
structure Preparation (h : ℕ) where
  elementary : ℕ → ℕ
  determinant : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℤ → ℕ
  basic : ∀ t, 2 ≤ t → elementary t ≤ t ^ h
  det : ∀ {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), 2 ≤ t → n ≤ t →
    (∀ i j, (A i j).natAbs.size + 1 ≤ t) → determinant A ≤ t ^ h

abbrev Buffer (n m : ℕ) := Point n m → ℤ

def lower (p : Point n m) (i : Fin (m + 1)) : Point n m := fun j =>
  ⟨(p j).val - (Finsupp.single i (1 : ℕ)) j, lt_of_le_of_lt (Nat.sub_le _ _) (p j).isLt⟩

theorem exponent_lower (p : Point n m) (i : Fin (m + 1)) :
    exponent (lower p i) = exponent p - Finsupp.single i 1 := by
  ext j
  simp [lower, exponent, Finsupp.tsub_apply]

/-- Two subtractions, a division, two multiplications. -/
def update (y : Point n m) (l : Layer n m) (T : Buffer n m) : Buffer n m := fun p =>
  ((n.factorial : ℤ) / ((y l.1).val - l.2.val : ℤ)) *
    ((if (p l.1).val ≠ 0 then T (lower p l.1) else 0) - l.2.val * T p)

/-- Initialize one coefficient per index and perform five arithmetic
operations per index per layer. The second component counts operations. -/
def weights (y : Point n m) : List (Layer n m) → Buffer n m × ℕ
  | [] => (fun p => if exponent p = 0 then 1 else 0, Fintype.card (Point n m))
  | l :: ls =>
    let w := weights y ls
    (update y l w.1, w.2 + 5 * Fintype.card (Point n m))

theorem weights_spec (y : Point n m) (ls : List (Layer n m)) (hl : ls.Nodup) :
    (weights y ls).1 = (fun p => cell y ls.toFinset (exponent p)) ∧
      (weights y ls).2 = (1 + 5 * ls.toFinset.card) * Fintype.card (Point n m) := by
  induction ls with
  | nil => simp [weights, cell_start]
  | cons l ls ih =>
    obtain ⟨hn,hl'⟩ := List.nodup_cons.mp hl
    have he : l ∉ ls.toFinset := by simpa using hn
    obtain ⟨h₁,h₂⟩ := ih hl'
    simp only [weights, List.toFinset_cons, h₁, h₂, card_insert_of_notMem he]
    constructor
    · funext p
      rw [cell_step _ _ _ he]
      simp only [update, exponent_lower, Finsupp.mem_support_iff]
      simp [exponent]
    · ring

/-- Per matrix entry, the constant term needs a division and a
multiplication, the scalar diagonal one multiplication, and the final
combination two additions. Each varying term needs four operations. -/
def matrixOps (n m : ℕ) := (5 + 4 * m) * n ^ 2

/-- One product for each denominator, n multiplications for n!, and two
sweeps to initialize the sum and write the output. -/
def setupOps (n m : ℕ) :=
  (m + 1) * n ^ 2 + n + 2 * Fintype.card (Point n m)

def sampleOps (y : Point n m) :=
  matrixOps n m + (3 + 5 * (layers y).card) * Fintype.card (Point n m)

variable (p : Preparation h) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

def rate := p.elementary (coeffBits (denseSize A₀ b X))

def sampleCost (y : Point n m) :=
  sampleOps y * rate p A₀ b X + p.determinant (matrixAt A₀ X y)

/-- Fold the sampled determinants into the accumulator. The last two
operations per exponent are multiplication and addition. -/
def prepare : List (Point n m) → Buffer n m × ℕ
  | [] => (0, setupOps n m * rate p A₀ b X)
  | y :: ys =>
    let z := prepare ys
    let w := weights y (layers y).toList
    let D := matrixAt A₀ X y
    (fun a => D.det * w.1 a + z.1 a,
      (matrixOps n m + w.2 + 2 * Fintype.card (Point n m)) * rate p A₀ b X +
        p.determinant D + z.2)

theorem prepare_spec (ys : List (Point n m)) (hy : ys.Nodup) :
    (prepare p A₀ b X ys).1 = (fun a => accumulate A₀ X ys.toFinset (exponent a)) ∧
    (prepare p A₀ b X ys).2 = setupOps n m * rate p A₀ b X +
      ∑ y ∈ ys.toFinset, sampleCost p A₀ b X y := by
  induction ys with
  | nil =>
    simp only [prepare, List.toFinset_nil, sum_empty, add_zero, and_true]
    funext a
    simp [accumulate]
  | cons y ys ih =>
    obtain ⟨hn,hy'⟩ := List.nodup_cons.mp hy
    have he : y ∉ ys.toFinset := by simpa using hn
    obtain ⟨h₁,h₂⟩ := ih hy'
    obtain ⟨hw,hc⟩ := weights_spec y _ (layers y).nodup_toList
    simp only [toList_toFinset] at hw hc
    simp only [prepare, List.toFinset_cons, h₁, h₂, hw, hc]
    constructor
    · funext a
      rw [accumulate_step _ _ _ _ he]
    · rw [sum_insert he, sampleCost]
      unfold sampleOps
      ring

def run := prepare p A₀ b X (univ : Finset (Point n m)).toList

theorem run_cost :
    (run p A₀ b X).2 = setupOps n m * rate p A₀ b X +
      ∑ y, sampleCost p A₀ b X y := by
  simpa [run] using (prepare_spec p A₀ b X _ (univ : Finset (Point n m)).nodup_toList).2

theorem run_entry (j : Fin n) (a : Fin m →₀ ℕ) (u : Point n m)
    (hu : exponent u = Finsupp.cons j.val a) :
    (run p A₀ b X).1 u = coeff a (dualSystem A₀ X j) := by
  have hh := (prepare_spec p A₀ b X _ (univ : Finset (Point n m)).nodup_toList).1
  simp only [run, hh, toList_toFinset, hu, table_entry]

end SmoothedSDP.QE
