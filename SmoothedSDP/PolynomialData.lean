import SmoothedSDP.Stages
import SmoothedSDP.RationalTest

/-!
# Finite polynomial descriptions of a stage

The parameter space may be represented by any type equivalent to the
domain in Euclidean coordinates. All statements about polynomial
evaluation use the actual real coordinates.
-/

noncomputable section
namespace SmoothedSDP.Multi
open MvPolynomial

/-- An explicit candidate count for each fixed subset of exposed rows. -/
def capacity (M E J P D C : ℕ) :=
  ((3 * (M + 1))^E * (3 * P)^J) * (D^E * (3 * (C + 1))^(2 * J))

structure Domain (K : Type) (d M N E D C : ℕ) where
  S : Finset (Fin d)
  size : S.card ≤ E
  g : (Fin M ⊕ Fin N) → MvPolynomial (Fin d) ℝ
  degree : ∀ b, degreeBound S D C (g b)
  depends : ∀ b, ∀ x y : Fin d → ℝ, (∀ j ∈ S, x j = y j) →
    eval x (g (.inl b)) = eval y (g (.inl b))
  coord : K → (Fin d → ℝ)
  inj : Function.Injective coord
  exactDomain : ∀ x : Fin d → ℝ, x ∈ Set.range coord ↔ ∀ b, eval x (g b) ≤ 0
  compact : IsCompact (Set.range coord)

/-- A redundant bounding inequality may ensure this uniform bound even
if the original descriptions do not have it. -/
def Domain.enclosed {K : Type} {d M N E D C : ℕ} (A : Domain K d M N E D C) : Prop :=
  ∃ H : Set (Fin d → ℝ), IsCompact H ∧
    ∀ x : Fin d → ℝ, (∀ b, eval x (A.g b) ≤ 1) → x ∈ H

/-- Deterministic row compression in the case of one polynomial test
per row. The additional predicate U must hold on each tight test. -/
def PolynomialCompression : Prop :=
  ∀ {K I Ω : Type} [Finite I] [Finite Ω] {d M N E D C J P : ℕ}
    (A : Domain K d M N E D C), A.enclosed → d ≤ J → 1 ≤ P → N ≤ J * P → 1 ≤ D →
    ∀ (f : I → Ω → MvPolynomial (Fin d) ℝ), (∀ i z, degreeBound A.S D C (f i z)) →
    ∀ (T U : K → I → Ω → Prop),
    (∀ q i z, T q i z ↔ eval (A.coord q) (f i z) ≤ 0) →
    (∀ q i z, eval (A.coord q) (f i z) = 0 → U q i z) →
    Compressed T U d (capacity M E J P D C)

end SmoothedSDP.Multi
