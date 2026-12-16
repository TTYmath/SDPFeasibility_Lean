import SmoothedSDP.PublishedTheorem
import SmoothedSDP.WeakWordSize

/-!
# The three remaining machine statements

Each hypothesis states the existence of one machine with a running time
and a specification of its output. In particular the weak hypothesis has
no choice function, output size bound or fixed enumeration of optimizers.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- Exact feasibility for 2r rational linear inequalities on the PSD cone. -/
def PKMachine : Prop :=
  ∃ (M : T) (a : ℕ), ∀ {n r : ℕ} (F : PK.System n r),
    2 ≤ n → 1 ≤ r → (∀ s, ((F s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) →
    ∃ b : Bool, Runs M (pkCode F) (((pkCode F).length + n ^ min (2*r) (n^2) + 2)^a) [b] ∧
      (b = true ↔ linearPSD F)

/-- One existential block with n integer polynomial inequalities in m variables. -/
def QEMachine : Prop :=
  ∃ (M : T) (a : ℕ), ∀ {n m : ℕ} (Y : QE.Buffer n m),
    2 ≤ n → 1 ≤ m → (∀ i, (QE.readout Y i).totalDegree ≤ n) →
    ∃ b : Bool, Runs M (qeCode Y) (((qeCode Y).length + n^m + 2)^a) [b] ∧
      (b = true ↔ polynomialFeasible (QE.readout Y))

def Solver.Correct (M : T) (d : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Code I] [Code J]
    (S : Weak.Slice I J) (k : ℕ), S.Valid →
      let x := pair (Binary.unary k) (slice S)
      ∃ Y : Matrix J J ℚ, Runs M x ((x.length + 2)^d) (mat Y) ∧ S.Solves k Y

/-- One generic weak minimization program. Its input consists of a unary
precision and the rational slice, with no reference to either face construction. -/
def WeakSDPMachine : Prop :=
  ∃ (M : T) (d : ℕ), Solver.Correct M d

namespace Solver
variable {h d : ℕ} {M : T} {R : Responses h}

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Code I] [Code J]

open Classical in
def solution (hm : Correct M d) (S : Weak.Slice I J) (k : ℕ) : Matrix J J ℚ :=
  if hv : S.Valid then (hm S k hv).choose else 0

theorem specification (hm : Correct M d) (S : Weak.Slice I J) (k : ℕ) (hv : S.Valid) :
    let x := pair (Binary.unary k) (slice S)
    Runs M x ((x.length + 2)^d) (mat (solution hm S k)) ∧ S.Solves k (solution hm S k) := by
  rw [solution, dif_pos hv]
  exact (hm S k hv).choose_spec

/-- The bound on every rational entry follows from how many bits the
machine can leave on its output stack and the length of the query. -/
theorem output (hm : Correct M d) : ∃ e : ℕ, 1 ≤ e ∧
    ∀ {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
      [Code U] [Code V] [ShortKeys U] [ShortKeys V] (S : Weak.Slice U V) (k : ℕ),
      S.Valid → ∀ i j, ratBinarySize (solution hm S k i j) ≤ Weak.fullCost e S k := by
  obtain ⟨e,he,hb⟩ := weakWordSize d
  refine ⟨e,he,?_⟩
  intro U V _ _ _ _ _ _ _ _ S k hv i j
  exact (Dense.matrix_entry_le _ i j).trans
    ((specification hm S k hv).1.length_le.trans (hb S k ShortKeys.bound ShortKeys.bound))

/-- Skip an unused length-prefixed header using a concrete stack machine. -/
theorem skip {P : W → W → Prop} (hp : PolyRel P) :
    PolyRel (fun x y => ∃ a b, x = pair a b ∧ P b y) := by
  letI : Closure := closure
  let Jobs := {p : W × W × W // P p.2.1 p.2.2}
  let c := Words.context (fun p : Jobs => pair p.val.1 p.val.2.1)
  have h : Fast c (fun p => p.val.2.1) :=
    Fast.apply Words.second (Fast.input c) (fun p => ⟨p.val.1,p.val.2.1,rfl,rfl⟩)
  have ho : Fast c (fun p => p.val.2.2) := Fast.apply hp h (fun p => p.property)
  obtain ⟨A,e,hA⟩ := ho
  refine ⟨A,e,?_⟩
  rintro _ y ⟨a,b,rfl,hb⟩
  exact hA ⟨(a,b,y),hb⟩

theorem routine (hm : Correct M d)
    (hs : ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      [Nonempty U] [Nonempty V] [Code U] [Code V] (S : Weak.Slice U V) (k : ℕ),
      R.weak S k = solution hm S k)
    (L : ℕ → ℕ → Type) [∀ n m, Fintype (L n m)] [∀ n m, DecidableEq (L n m)]
    [∀ n m, Code (L n m)] : WeakRoutine R L := by
  let P (x y : W) := Runs M x ((x.length + 2)^d) y
  have hp : PolyRel P := ⟨M,d,fun _ _ h => h⟩
  obtain ⟨B,e,hB⟩ := skip (skip hp)
  refine ⟨B,e,?_⟩
  rintro _ _ ⟨n,m,k,hl,S,hv,rfl,rfl⟩
  rw [hs]
  exact hB _ _ ⟨_,_,rfl,_,_,rfl,(specification hm S k hv).1⟩

/-- A single weak solver supplies every response needed for approximation.
The Boolean fields here only record the mathematical decisions. -/
theorem faces (weak : WeakSDPMachine) :
    ∃ (e : ℕ) (R : Responses e), 1 ≤ e ∧ WeakPrograms R := by
  classical
  obtain ⟨C,c,hC⟩ := weak
  obtain ⟨e,he,hsize⟩ := output hC
  let R : Responses e := {
    pk := fun F => decide (linearPSD F)
    qe := fun F => decide (polynomialFeasible F)
    weak := fun S k => solution hC S k
    pk_correct := fun _ _ => decide_eq_true_iff
    qe_correct := fun _ => decide_eq_true_iff
    weak_correct := fun S k hv => (specification hC S k hv).2
    weak_output := fun S k hv => hsize S k hv }
  refine ⟨e,R,he,routine hC ?_ _,routine hC ?_ _⟩
  · intros; rfl
  · intros; rfl

private theorem agree {x y : Bool} {p : Prop}
    (hx : x = true ↔ p) (hy : y = true ↔ p) : x = y := by
  cases x <;> cases y <;> simp_all

theorem pkTime (pk : PKMachine) (ans : ∀ {n r : ℕ}, PK.System n r → Bool)
    (correct : ∀ {n r : ℕ} (F : PK.System n r),
      (∀ i, ((F i).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) → (ans F = true ↔ linearPSD F)) :
    PKTime ans := by
  obtain ⟨A,a,hA⟩ := pk
  refine ⟨A,a,?_⟩
  intro n r F hn hr hs
  obtain ⟨v,hv,hp⟩ := hA F hn hr hs
  rw [agree hp (correct F hs)] at hv
  exact hv

theorem qeTime (qe : QEMachine) (ans : ∀ {n m : ℕ}, QE.System n m → Bool)
    (correct : ∀ {n m : ℕ} (F : QE.System n m), ans F = true ↔ polynomialFeasible F) :
    QETime ans := by
  obtain ⟨B,b,hB⟩ := qe
  refine ⟨B,b,?_⟩
  intro n m Y hn hm hd
  obtain ⟨v,hv,hp⟩ := hB Y hn hm hd
  rw [agree hp (correct _)] at hv
  exact hv

theorem pkRoutine (pk : PKMachine) (R : Responses h) : PKRoutine R :=
  pkTime pk R.pk R.pk_correct

theorem qeRoutine (qe : QEMachine) (R : Responses h) : QERoutine R :=
  qeTime qe R.qe R.qe_correct

/-- The three generic machines supply all responses and time bounds. -/
theorem published (pk : PKMachine) (qe : QEMachine) (weak : WeakSDPMachine) :
    PublishedSolvers := by
  obtain ⟨e,R,he,w⟩ := faces weak
  exact ⟨e,R,he,pkRoutine pk R,qeRoutine qe R,w.weakP,w.weakD⟩

end Solver
end SmoothedSDP
