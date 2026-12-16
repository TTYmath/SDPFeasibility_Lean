import SmoothedSDP.WeakMethod
import SmoothedSDP.SolverContracts
import SmoothedSDP.DeterminantMachine

/-!
# One binary weak SDP optimizer for all dimensions and encodings

The finite words used for the computation lie in a single small type.
We index the uniformity proof by the legal input-output pairs, choosing a
representation for each pair. The input to the machine is always exactly
the precision followed by the encoded slice.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- A uniform rational weak optimizer, discharging the weak machine
hypothesis of the binary smoothed feasibility reduction. -/
theorem weak_machine : WeakSDPMachine := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  let legal (p : W × W) := ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (_ : Nonempty J) (_ : DecidableEq J) (_ : Code I) (_ : Code J)
    (S : Weak.Slice I J) (k : ℕ),
    p.1 = pair (Binary.unary k) (slice S) ∧ p.2 = mat (S.solve k)
  let Jobs := Subtype legal
  have hw : ∀ a : Jobs, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (_ : Nonempty J) (_ : DecidableEq J) (_ : Code I) (_ : Code J)
      (S : Weak.Slice I J) (k : ℕ),
      a.val.1 = pair (Binary.unary k) (slice S) ∧ a.val.2 = mat (S.solve k) :=
    fun a => a.property
  choose I J fi fj ne de ci cj S k h using hw
  letI : ∀ a, Fintype (I a) := fi
  letI : ∀ a, Fintype (J a) := fj
  letI : ∀ a, Nonempty (J a) := ne
  letI : ∀ a, DecidableEq (J a) := de
  letI : ∀ a, Code (I a) := ci
  letI : ∀ a, Code (J a) := cj
  let c := Words.context (fun a : Jobs => a.val.1)
  have hx : Fast c (fun a => pair (Binary.unary (k a)) (slice (S a))) :=
    (Fast.input c).congr fun a => (h a).1
  have hy : Fast c (fun a => a.val.2) :=
    (slice_solve (S := S) (k := k) hx.second hx.first).congr (fun a => (h a).2.symm)
  obtain ⟨M,d,hM⟩ := hy
  refine ⟨M,d,?_⟩
  intro U V _ _ _ _ _ _ T l hv
  classical
  let y := T.solve l
  let a : Jobs := ⟨(pair (Binary.unary l) (slice T),mat y),
    U,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    T,l,rfl,rfl⟩
  exact ⟨y,hM a,T.solves l hv⟩

/-- The full statement with the machine and time exponent preceding
dimensions, rational data, and requested precision. -/
theorem weak_optimization :
    ∃ (M : T) (d : ℕ), ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      [Code I] [Code J] (S : Weak.Slice I J) (k : ℕ), S.Valid →
        let x := pair (Binary.unary k) (slice S)
        ∃ Y : Matrix J J ℚ, Runs M x ((x.length + 2)^d) (mat Y) ∧
          Y.map (Rat.cast : ℚ → ℝ) ∈ S.feasible ∧
          ∀ Z ∈ S.feasible, ((S.objective * Y).trace : ℝ) ≤ S.value Z + ((2 : ℝ)^k)⁻¹ :=
  weak_machine

end SmoothedSDP
