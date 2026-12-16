import SmoothedSDP.MatrixCase
import SmoothedSDP.PivotEvent
import SmoothedSDP.MinorUnion

/-!
# Reduction of the matrix probability estimate to a fixed minor

Choose a completion of the kernel matrix before exposing the second
draw. The fixed-minor event is defined entirely on that draw. The
estimate required here is proved in Equation41.lean using Lemma 10.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix

variable {n m N ℓ s e u C : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {w : Contacts hA h₀ b dual N ℓ}

/-- The per-minor probability estimate before summing over the choices
of columns. The contacts only restrict which records must be considered. -/
def ColumnTest (w : Contacts hA h₀ b dual N ℓ) (ξ : ℝ) (C s e u : ℕ) : Prop :=
  let W := (2 : ℝ) ^ ℓ
  let β := beta W (true, s, e, u)
  ∀ (k : BandShape n m) (z : MatrixRecord n e), m < k.total →
    (∃ U, inClass w ξ s u k z U) →
    ∀ D, KernelBasis W z.2 D →
    ∀ T, Completes (e := e) D T → ∀ (V : FirstDraw n m (2 ^ ℓ)) f,
      Grid.prob (PivotEvent A₀ A N s u k z D T V f) ≤ k.secondRate e C W β

theorem ColumnTest.second (ht : ColumnTest w ξ C s e u)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hℓ : ℓ ≤ N) (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) :
    SecondTest w ξ (C + 2) s e u := by
  intro k z hk hc D hD V
  obtain ⟨U,hU⟩ := hc
  have he := rows_le_cols z.2 hU.2.1
  obtain ⟨T,hT⟩ := hD.completion he
  refine minor_union k (by omega) he (by positivity) _
    (PivotEvent A₀ A N s u k z D T V) ?_ (ht k z hk ⟨U,hU⟩ D hD T hT V)
  intro P hP
  exact secondDrawEvent.pivot_event hP hT hn hm hmn hnN hmN hℓ hA₀ hf hW hξ

/-- Intermediate probability bounds. Equation41.lean proves the matrix field. -/
structure ColumnBounds (w : Contacts hA h₀ b dual N ℓ) (ξ B : ℝ) (C : ℕ) : Prop where
  translation : prob (part (badGrid hA h₀ b dual N ℓ)
    fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 360)
  vector : ∀ s e u, (false, s, e, u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ →
    FixedX (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u
  matrix : ∀ s e u, (true, s, e, u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ →
    ColumnTest w ξ C s e u

theorem ColumnBounds.tests (h : ColumnBounds w ξ B C)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hℓ : ℓ ≤ N) (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) :
    TestBounds w ξ B (C + 2) :=
  ⟨h.translation,h.vector,fun s e u hu =>
    (h.matrix s e u hu).second hn hm hmn hnN hmN hℓ hA₀ hf hW hξ⟩

end SmoothedSDP.Lattice
