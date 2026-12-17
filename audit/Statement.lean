import CodeModel
import TapeModel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# A second statement of Theorem 1

The definitions here have no dependency on the SmoothedSDP library.
Indexing starts at zero. Each upper-triangular position receives one digit.
The values of all the other entries are determined by symmetry.
-/
namespace Fidelity
noncomputable section

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Upper (n : ℕ) := {jk : Fin n × Fin n // jk.1 ≤ jk.2}
abbrev Index (n m : ℕ) := Fin m × Upper n
abbrev Draw (n m ℓ : ℕ) := Index n m → Fin (2 ^ ℓ)

def bits (n m ℓ : ℕ) := m * (n * (n + 1) / 2) * ℓ

variable {n m ℓ : ℕ}

def ordered (j k : Fin n) : Upper n :=
  ⟨(min j k, max j k), (min_le_left j k).trans (le_max_left j k)⟩

def realized (A : Fin m → Square n) (u : Draw n m ℓ) : Fin m → Square n :=
  fun i => Matrix.of fun j k => A i j k + ((u (i, ordered j k)).val : ℚ)

def symmetric (A : Square n) := ∀ j k, A j k = A k j

/-- Real symmetry and nonnegativity of every quadratic form. -/
def psd (X : Fin n → Fin n → ℝ) : Prop :=
  (∀ j k, X j k = X k j) ∧
  ∀ z : Fin n → ℝ, 0 ≤ ∑ j, z j * (∑ k, X j k * z k)

/-- Equation (P), with the trace expanded in coordinates. -/
def primal (b : Fin m → ℚ) (B : Fin m → Square n) : Prop :=
  ∃ X : Fin n → Fin n → ℝ, psd X ∧
    ∀ i, (∑ j, ∑ k, (B i j k : ℝ) * X k j) = (b i : ℝ)

/-- Equation (D), with the pencil written entry by entry. -/
def dual (A₀ : Square n) (B : Fin m → Square n) : Prop :=
  ∃ x : Fin m → ℝ, psd (fun j k => (A₀ j k : ℝ) + ∑ i, x i * (B i j k : ℝ))

/-- Only the realized input goes to the device. The time function is
constrained by the first halting transition on each draw. The same
polynomial bounds the mean and sets the strict cutoff for the tail. -/
def guarantee (D : Device) (c C : ℝ) (p ℓ : ℕ) (A₀ : Square n) (b : Fin m → ℚ)
    (A : Fin m → Square n) (question : (Fin m → Square n) → Prop) : Prop :=
  let N := (code A₀ b A).length + bits n m ℓ
  ∃ t : Draw n m ℓ → ℕ,
    (∀ u, ∃ r, First D (code A₀ b (realized A u)) (t u) r ∧
      (r = true ↔ question (realized A u))) ∧
    (∑ u, (t u : ℝ)) / (2 : ℝ) ^ bits n m ℓ ≤ (2 * (N : ℝ)) ^ p ∧
    (Fintype.card {u : Draw n m ℓ // (2 * N) ^ p < t u} : ℝ) / (2 : ℝ) ^ bits n m ℓ ≤
      (2 : ℝ) ^ (-(c * ℓ * m)) ∧
    (2 : ℝ) ^ (-(c * ℓ * m)) ≤ (n : ℝ) ^ (-(c * C * m))

/-- The two machines and the constants are uniform over all dimensions,
precisions, rational data, and samples. -/
def Manuscript : Prop :=
  ∃ (P D : Device) (c C : ℝ) (p : ℕ), 0 < c ∧ 0 < C ∧
    ∀ (n m ℓ : ℕ), 2 ≤ n → 1 ≤ m → m < n * (n + 1) / 2 →
      C * (Real.log n / Real.log 2) ≤ (ℓ : ℝ) →
      ∀ (A₀ : Square n) (b : Fin m → ℚ) (A : Fin m → Square n),
        symmetric A₀ → (∀ i, symmetric (A i)) →
        guarantee P c C p ℓ A₀ b A (primal b) ∧ guarantee D c C p ℓ A₀ b A (dual A₀)

end
end Fidelity
