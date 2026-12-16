import SmoothedSDP.XShape
import SmoothedSDP.XPivotBasic
import SmoothedSDP.XContact

/-!
# Events for a fixed vector pivot record

The order of the discarded leading pivots is existential. Only the
recorded tail and the counts at the different scales are charged.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Contact Scales

variable {n m e s u N ℓ : ℕ}

namespace XShape

abbrev H (k : XShape n m) := Fintype.card (Trail n k.r)
abbrev h (k : XShape n m) (i : ℕ) := Fintype.card (Trail n (k.a i))
def dV (k : XShape n m) (e i : ℕ) := k.H - k.h (i-1) + e + 1
def dP (k : XShape n m) (e i : ℕ) := k.h (levels m - i) + e + 2

def loc (k : XShape n m) : Fin k.H ↪ Fin (triangleDim n) where
  toFun a := let p := (Fintype.equivFin (Trail n k.r)).symm a
             Fintype.equivFin _ s(k.σ p.val.1, k.σ p.val.2)
  inj' := by
    intro a b hab
    apply (Fintype.equivFin (Trail n k.r)).symm.injective
    dsimp only at hab
    generalize ha : (Fintype.equivFin (Trail n k.r)).symm a = x at *
    generalize hb : (Fintype.equivFin (Trail n k.r)).symm b = y at *
    replace hab := (Fintype.equivFin (Sym2 (Fin n))).injective hab
    rcases Sym2.eq_iff.mp hab with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Subtype.ext (Prod.ext (k.σ.injective hx) (k.σ.injective hy))
    · have h₁ := k.σ.injective hx
      have h₂ := k.σ.injective hy
      have h₃ := x.property.2
      have h₄ := y.property.2
      exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem loc_apply (k : XShape n m) (a : Fin k.H) :
    let p := (Fintype.equivFin (Trail n k.r)).symm a
    k.loc a = Fintype.equivFin _ s(k.σ p.val.1, k.σ p.val.2) := rfl

def Fits (k : XShape n m) (N s : ℕ) (H : Matrix (Fin n) (Fin n) ℝ)
    (τ : Equiv.Perm (Fin n)) : Prop :=
  (∀ j : Fin n, k.r ≤ j.val → k.σ j = τ j) ∧
  (∀ i < levels m, ∀ j : Fin n, k.a i ≤ j.val →
    pivotValue H τ j ≤ (precisionBase N ^ stageNat s (depth m) (i+1))⁻¹) ∧
  (∀ i < levels m, k.r < k.a i → ∀ j : Fin n, j.val < k.a i →
    (precisionBase N ^ stageNat s (depth m) (i+1))⁻¹ ≤ pivotValue H τ j)

end XShape

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ} {dual : Bool}

def xRecord (w : Contacts hA h₀ b dual N ℓ) (Q : Matrix (Fin e) (Fin m) ℤ)
    (ξ : ℝ) (s u : ℕ) (k : XShape n m) (U : ↥(badGrid hA h₀ b dual N ℓ)) : Prop :=
  xContact w Q ξ s u U ∧
  ∃ x₀, CoefficientProjection Q (w U).x x₀ ((precisionBase N ^ s)⁻¹) ∧
    ‖x₀‖ ≤ 2 ∧
    let Z := xStar N s (perturbed A U.val) A₀ x₀ (w U).t
    (∀ i j, |Z i j| ≤ precisionBase N) ∧
    Real.sqrt (∑ i, ∑ j, (Z * (w U).Y) i j ^ 2) ≤ (precisionBase N ^ (s-3))⁻¹ ∧
    ∃ τ, Nonempty (XPivot Z τ) ∧ k.Fits N s Z τ

end SmoothedSDP.Lattice
