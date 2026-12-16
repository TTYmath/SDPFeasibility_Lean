import SmoothedSDP.TestWork

/-!
# Worst-case charges determined by the input

Only the answers and their mathematical specifications are supplied externally.
The arithmetic, intermediate length, and bit charges use the full allowances
of the respective interfaces, evaluated at the smallest admissible input sizes.
-/

noncomputable section
namespace SmoothedSDP
open Finset Uniform

namespace PK
variable {h n r τ : ℕ}

def inputBits (F : System n r) : ℕ :=
  max 1 (univ.sup fun s => max (ratBinarySize (F s).2)
    (univ.sup fun i => univ.sup fun j => ratBinarySize ((F s).1 i j)))

theorem inputBits_le (F : System n r) :
    inputBits F ≤ τ ↔ 1 ≤ τ ∧ ∀ s,
      ratBinarySize (F s).2 ≤ τ ∧ ∀ i j, ratBinarySize ((F s).1 i j) ≤ τ := by
  simp only [inputBits, max_le_iff, Finset.sup_le_iff, mem_univ, true_implies]

theorem sized_inputBits (F : System n r)
    (hs : ∀ s, ((F s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    1 ≤ inputBits F ∧ Sized F (inputBits F) := by
  obtain ⟨hp, hb⟩ := (inputBits_le F).mp le_rfl
  exact ⟨hp, fun s => ⟨hs s, hb s⟩⟩

def fullOps (h : ℕ) (_F : System n r) := 2 * r * n ^ (h * min (2 * r) (n ^ 2))
def fullBits (h : ℕ) (F : System n r) := inputBits F * n ^ (h * min (2 * r) (n ^ 2))
def fullCost (h : ℕ) (F : System n r) := fullOps h F * (1 + fullBits h F) ^ h

theorem Solver.le_full (p : Solver h) (F : System n r) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hs : ∀ s, ((F s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    p.operations F ≤ fullOps h F ∧ p.bits F ≤ fullBits h F ∧ p.cost F ≤ fullCost h F := by
  obtain ⟨ht, hf⟩ := sized_inputBits F hs
  obtain ⟨ho, hb⟩ := p.bounds F hn hr ht hf
  exact ⟨ho, hb, (p.bitCost F).trans (Nat.mul_le_mul ho
    (Nat.pow_le_pow_left (Nat.add_le_add_left hb _) _))⟩

end PK

namespace QE
variable {h s m d τ n t : ℕ}

def inputDegree (F : System s m) : ℕ :=
  max 2 (univ.sup fun i => (F i).totalDegree)

/-- Coefficients outside the support are zero, costing one sign bit. -/
def inputBits (F : System s m) : ℕ :=
  max 1 (univ.sup fun i => (F i).support.sup fun a =>
    (MvPolynomial.coeff a (F i)).natAbs.size + 1)

theorem input_le (F : System s m) :
    inputDegree F ≤ d ∧ inputBits F ≤ τ ↔ 2 ≤ d ∧ 1 ≤ τ ∧ Sized F d τ := by
  simp only [inputDegree, inputBits, max_le_iff, Finset.sup_le_iff, mem_univ, true_implies]
  constructor
  · rintro ⟨⟨hd, hdeg⟩, hτ, hbits⟩
    refine ⟨hd, hτ, fun i => ⟨hdeg i, fun a => ?_⟩⟩
    by_cases ha : a ∈ (F i).support
    · exact hbits i a ha
    · rw [MvPolynomial.notMem_support_iff.mp ha]
      exact hτ
  · rintro ⟨hd, hτ, hf⟩
    exact ⟨⟨hd, fun i => (hf i).1⟩, hτ, fun i a _ => (hf i).2 a⟩

theorem sized_input (F : System s m) :
    2 ≤ inputDegree F ∧ 1 ≤ inputBits F ∧ Sized F (inputDegree F) (inputBits F) :=
  (input_le F).mp ⟨le_rfl, le_rfl⟩

def fullOps (h : ℕ) (F : System s m) := s ^ (m + 1) * inputDegree F ^ (h * m)
def fullBits (h : ℕ) (F : System s m) := (1 + inputBits F) * inputDegree F ^ (h * m)
def fullCost (h : ℕ) (F : System s m) := fullOps h F * (1 + fullBits h F) ^ h

theorem Solver.le_full (q : Solver h) (F : System s m) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    q.operations F ≤ fullOps h F ∧ q.bits F ≤ fullBits h F ∧ q.cost F ≤ fullCost h F := by
  obtain ⟨hd, hτ, hf⟩ := sized_input F
  obtain ⟨ho, hb⟩ := q.bounds F hs hm hd hτ hf
  exact ⟨ho, hb, (q.bitCost F).trans (Nat.mul_le_mul ho
    (Nat.pow_le_pow_left (Nat.add_le_add_left hb _) _))⟩

def detBits (A : Matrix (Fin n) (Fin n) ℤ) :=
  max 2 (max n (univ.sup fun i => univ.sup fun j => (A i j).natAbs.size + 1))

theorem detBits_le (A : Matrix (Fin n) (Fin n) ℤ) :
    detBits A ≤ t ↔ 2 ≤ t ∧ n ≤ t ∧ ∀ i j, (A i j).natAbs.size + 1 ≤ t := by
  simp only [detBits, max_le_iff, Finset.sup_le_iff, mem_univ, true_implies]

def fullPreparation (h : ℕ) : Preparation h where
  elementary t := t ^ h
  determinant A := detBits A ^ h
  basic _ _ := le_rfl
  det A ht hn he := Nat.pow_le_pow_left ((detBits_le A).mpr ⟨ht, hn, he⟩) _

theorem Preparation.elementary_le_full (p : Preparation h) (t : ℕ) (ht : 2 ≤ t) :
    p.elementary t ≤ (fullPreparation h).elementary t := p.basic t ht

theorem Preparation.determinant_le_full (p : Preparation h) (A : Matrix (Fin n) (Fin n) ℤ) :
    p.determinant A ≤ (fullPreparation h).determinant A := by
  obtain ⟨ht, hn, he⟩ := (detBits_le A).mp le_rfl
  exact p.det A ht hn he

theorem run_cost_le_full (p : Preparation h) (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (b : Fin m → ℚ) (X : RatTuple n m) :
    (run p A₀ b X).2 ≤ (run (fullPreparation h) A₀ b X).2 := by
  have hr : rate p A₀ b X ≤ rate (fullPreparation h) A₀ b X :=
    p.elementary_le_full _ (by unfold coeffBits; omega)
  rw [run_cost, run_cost]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hr) (sum_le_sum fun y _ =>
    Nat.add_le_add (Nat.mul_le_mul_left _ hr) (p.determinant_le_full _))

end QE

namespace Weak
variable {h : ℕ} {I J : Type} [Fintype I] [Fintype J]

def fullCost (h : ℕ) (S : Slice I J) (k : ℕ) :=
  (S.bits + Fintype.card I + Fintype.card J + S.ratioBits + k + 1) ^ h

theorem Oracle.cost_le_full [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    (O : Oracle h) (S : Slice I J) (k : ℕ) (hv : S.Valid) :
    O.cost S k ≤ fullCost h S k := O.bound S k hv

end Weak


/-- Solver responses with correctness specifications and the weak output
length guarantee. These inputs carry no costs or operation counts. -/
structure Responses (h : ℕ) where
  pk : ∀ {n r : ℕ}, PK.System n r → Bool
  qe : ∀ {s m : ℕ}, QE.System s m → Bool
  weak : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [Code I] [Code J], Weak.Slice I J → ℕ → Matrix J J ℚ
  pk_correct : ∀ {n r : ℕ} (F : PK.System n r),
    (∀ i, ((F i).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) → (pk F = true ↔ linearPSD F)
  qe_correct : ∀ {s m : ℕ} (F : QE.System s m), qe F = true ↔ polynomialFeasible F
  weak_correct : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [Code I] [Code J]
    (S : Weak.Slice I J) (k : ℕ), S.Valid → S.Solves k (weak S k)
  weak_output : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [Code I] [Code J] [ShortKeys I] [ShortKeys J]
    (S : Weak.Slice I J) (k : ℕ), S.Valid →
      ∀ i j, ratBinarySize (weak S k i j) ≤ Weak.fullCost h S k

variable {h n m r s : ℕ}

/-- Reconstruct the complete costed interface with all charges at their
prescribed upper bounds. -/
def Responses.full (a : Responses h) : Algorithms h where
  pk := {
    answer := a.pk
    operations := PK.fullOps h
    bits := PK.fullBits h
    cost := PK.fullCost h
    correct := a.pk_correct
    bounds := by
      intro n r τ F _ _ hτ hf
      have hb := (PK.inputBits_le F).mpr ⟨hτ, fun s => (hf s).2⟩
      exact ⟨le_rfl, Nat.mul_le_mul_right _ hb⟩
    bitCost := fun _ => le_rfl }
  qe := {
    answer := a.qe
    operations := QE.fullOps h
    bits := QE.fullBits h
    cost := QE.fullCost h
    correct := a.qe_correct
    bounds := by
      intro s m d τ F _ _ hd hτ hf
      obtain ⟨hd', hτ'⟩ := (QE.input_le F).mpr ⟨hd, hτ, hf⟩
      exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' _),
        Nat.mul_le_mul (Nat.add_le_add_left hτ' _) (Nat.pow_le_pow_left hd' _)⟩
    bitCost := fun _ => le_rfl }
  arith := QE.fullPreparation h
  weak := {
    solve := a.weak
    cost := Weak.fullCost h
    correct := a.weak_correct
    output := a.weak_output
    bound := fun _ _ _ => le_rfl }

namespace Algorithms

variable (alg : Algorithms h)

def responses : Responses h where
  pk := alg.pk.answer
  qe := alg.qe.answer
  weak := alg.weak.solve
  pk_correct := alg.pk.correct
  qe_correct := alg.qe.correct
  weak_correct := alg.weak.correct
  weak_output := fun S k hv i j =>
    (alg.weak.output S k hv i j).trans (alg.weak.cost_le_full S k hv)

/-- Erase all supplied costs and use the full input-dependent budgets. -/
def upper : Algorithms h := alg.responses.full

@[simp] theorem upper_pk_answer (F : PK.System n r) :
    alg.upper.pk.answer F = alg.pk.answer F := rfl

@[simp] theorem upper_qe_answer (F : QE.System s m) :
    alg.upper.qe.answer F = alg.qe.answer F := rfl

@[simp] theorem upper_weak_solve {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] [Code I] [Code J]
    (S : Weak.Slice I J) (k : ℕ) :
    alg.upper.weak.solve S k = alg.weak.solve S k := rfl

theorem pk_le_upper (F : PK.System n r) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hs : ∀ s, ((F s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    alg.pk.operations F ≤ alg.upper.pk.operations F ∧
    alg.pk.bits F ≤ alg.upper.pk.bits F ∧ alg.pk.cost F ≤ alg.upper.pk.cost F :=
  alg.pk.le_full F hn hr hs

theorem qe_le_upper (F : QE.System s m) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    alg.qe.operations F ≤ alg.upper.qe.operations F ∧
    alg.qe.bits F ≤ alg.upper.qe.bits F ∧ alg.qe.cost F ≤ alg.upper.qe.cost F :=
  alg.qe.le_full F hs hm

theorem weak_le_upper {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] (S : Weak.Slice I J) (k : ℕ) (hv : S.Valid) :
    alg.weak.cost S k ≤ alg.upper.weak.cost S k := alg.weak.cost_le_full S k hv

theorem elementary_le_upper (t : ℕ) (ht : 2 ≤ t) :
    alg.arith.elementary t ≤ alg.upper.arith.elementary t := alg.arith.elementary_le_full t ht

theorem determinant_le_upper (A : Matrix (Fin n) (Fin n) ℤ) :
    alg.arith.determinant A ≤ alg.upper.arith.determinant A := alg.arith.determinant_le_full A

end Algorithms

namespace Work

variable (alg : Algorithms h) (A₀ : Matrix (Fin n) (Fin n) ℚ)
  (b : Fin m → ℚ) (X : RatTuple n m)

@[simp] theorem exactAnswer_upper (dual : Bool) :
    exactAnswer alg.upper A₀ b X dual = exactAnswer alg A₀ b X dual := by
  simp only [exactAnswer, QE.readout_eq, Algorithms.upper_qe_answer, Algorithms.upper_pk_answer]

theorem exactWork_le_upper (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hX : ∀ i, (realTuple X i).IsHermitian) (dual : Bool) :
    exactWork alg A₀ b X dual ≤ exactWork alg.upper A₀ b X dual := by
  unfold exactWork
  apply Nat.add_le_add_left
  split
  · rw [QE.dualCost, QE.dualCost, QE.readout_eq, QE.readout_eq]
    exact Nat.add_le_add (QE.run_cost_le_full alg.arith A₀ b X)
      (alg.qe_le_upper (dualSystem A₀ X) (by omega) hm).2.2
  · exact (alg.pk_le_upper _ hn hm (fun i => (PK.primal_sized A₀ b X hX i).1)).2.2

end Work

namespace Algorithms

variable (alg : Algorithms h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)
  (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
  (hX : ∀ i, (realTuple X i).IsHermitian)

@[simp] theorem upper_primalEst (f : PrimalFace m) (k : ℕ) :
    alg.upper.weak.primalEst A₀ b X f k = alg.weak.primalEst A₀ b X f k := rfl

@[simp] theorem upper_dualEst (f : DualFace m) (k : ℕ) :
    alg.upper.weak.dualEst A₀ b X f k = alg.weak.dualEst A₀ b X f k := rfl

variable [NeZero n] [NeZero m]
include h₀ hX

theorem primalCost_le_upper (f : PrimalFace m) (k : ℕ) :
    alg.weak.primalCost A₀ b X f k ≤ alg.upper.weak.primalCost A₀ b X f k :=
  Nat.add_le_add_left (alg.weak_le_upper _ k (primalSlice_geometry A₀ b X h₀ hX f).1) _

theorem dualCost_le_upper (f : DualFace m) (k : ℕ) :
    alg.weak.dualCost A₀ b X f k ≤ alg.upper.weak.dualCost A₀ b X f k :=
  Nat.add_le_add_left (alg.weak_le_upper _ k (dualSlice_geometry A₀ b X h₀ hX f).1) _

end Algorithms

namespace Responses

variable (a : Responses h)

theorem pk_cost_pos (F : PK.System n r) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    0 < a.full.pk.cost F := by
  change 0 < PK.fullCost h F
  unfold PK.fullCost PK.fullOps
  positivity

theorem qe_cost_pos (F : QE.System s m) (hs : 1 ≤ s) :
    0 < a.full.qe.cost F := by
  change 0 < QE.fullCost h F
  have hd := (QE.sized_input F).1
  unfold QE.fullCost QE.fullOps
  positivity

theorem weak_cost_pos {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] (S : Weak.Slice I J) (k : ℕ) :
    0 < a.full.weak.cost S k := by
  change 0 < Weak.fullCost h S k
  unfold Weak.fullCost
  positivity

end Responses
end SmoothedSDP
