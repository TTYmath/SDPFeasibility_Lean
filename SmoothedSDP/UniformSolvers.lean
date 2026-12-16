import SmoothedSDP.UniformDual
import SmoothedSDP.UniformSliceDual
import SmoothedSDP.FullCost

/-!
# Published solver assumptions at the level of binary machines

Each input is an explicit array of rational or integer coefficients.
There are no perturbations, distribution parameters, or sign statistics
in the three interfaces. The two index conventions for the weak solver
specify only how to serialize a general trace equality problem.
-/
namespace SmoothedSDP.Uniform
open Tape

variable {h n m r : ℕ}

def pkCode (F : PK.System n r) : W :=
  pair (Binary.unary n) (pair (Binary.unary r)
    (table fun s => pair (mat (F s).1) (Binary.rational (F s).2)))

def qeCode (Y : QE.Buffer n m) : W :=
  pair (Binary.unary n) (pair (Binary.unary m)
    (table fun p => Binary.rational (Y p : ℚ)))

def weakCode {J : Type} [Code J] (n m k : ℕ) (S : Weak.Slice (J × J) J) : W :=
  pair (Binary.unary n) (pair (Binary.unary m) (pair (Binary.unary k) (slice S)))

def WeakRoutine (R : Responses h) (J : ℕ → ℕ → Type)
    [∀ n m, Fintype (J n m)] [∀ n m, DecidableEq (J n m)] [∀ n m, Code (J n m)] : Prop :=
  PolyRel fun x y => ∃ (n m k : ℕ) (_ : Nonempty (J n m))
      (S : Weak.Slice (J n m × J n m) (J n m)),
    S.Valid ∧ x = weakCode n m k S ∧ y = mat (R.weak S k)

def PKTime (ans : ∀ {n r : ℕ}, PK.System n r → Bool) : Prop :=
  ∃ (D : T) (k : ℕ), ∀ {n r : ℕ} (F : PK.System n r),
    2 ≤ n → 1 ≤ r → (∀ s, ((F s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) →
      Runs D (pkCode F) (((pkCode F).length + n ^ min (2*r) (n^2) + 2)^k) [ans F]

def QETime (ans : ∀ {n m : ℕ}, QE.System n m → Bool) : Prop :=
  ∃ (D : T) (k : ℕ), ∀ {n m : ℕ} (Y : QE.Buffer n m),
    2 ≤ n → 1 ≤ m → (∀ i, (QE.readout Y i).totalDegree ≤ n) →
      Runs D (qeCode Y) (((qeCode Y).length + n^m + 2)^k) [ans (QE.readout Y)]

abbrev PKRoutine (R : Responses h) := PKTime R.pk
abbrev QERoutine (R : Responses h) := QETime R.qe

def BySide (R : Responses h) (dual : Bool) : Prop :=
  if dual then QERoutine R else PKRoutine R

structure WeakPrograms (R : Responses h) : Prop where
  weakP : WeakRoutine R PrimalIndex
  weakD : WeakRoutine R DualIndex

/-- Uniform Turing versions of the three external bounds. The QE array
uses all exponents 0 through n in every variable. Its n lower z slices
encode the polynomials. Only systems of total degree at most n are used.
The exponent for binary simulation may be any fixed constant. -/
structure Published (R : Responses h) : Prop where
  positive : 1 ≤ h
  pk : PKRoutine R
  qe : QERoutine R
  weakP : WeakRoutine R PrimalIndex
  weakD : WeakRoutine R DualIndex

theorem Published.faces {R : Responses h} (p : Published R) : WeakPrograms R :=
  ⟨p.weakP,p.weakD⟩

theorem Published.side {R : Responses h} (p : Published R) (dual : Bool) : BySide R dual := by
  cases dual
  · exact p.pk
  · exact p.qe

variable {α : Type} {c : Ctx α} {R : Responses h} {n m r : α → ℕ}
  {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ} {X : ∀ a, RatTuple (n a) (m a)}
  [Closure] [Basic]

omit [Basic] in
theorem Fast.pkCode_ready {F : ∀ a, PK.System (n a) (r a)}
    (hn : N c n) (hr : N c r)
    (hf : Fast c (fun a => table fun s =>
      Tape.pair (mat (F a s).1) (Binary.rational (F a s).2))) :
    Fast c (fun a => pkCode (F a)) := hn.pair (hr.pair hf)

omit [Basic] in
theorem Published.pk_run {ans : ∀ {n r : ℕ}, PK.System n r → Bool} (p : PKTime ans)
    {F : ∀ a, PK.System (n a) (r a)}
    (hn : ∀ a, 2 ≤ n a) (hr : ∀ a, 1 ≤ r a)
    (hs : ∀ a s, ((F a s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hf : Fast c (fun a => pkCode (F a)))
    (ht : Poly c (fun a => (n a) ^ min (2 * r a) (n a ^ 2))) :
    Fast c (fun a => [ans (F a)]) := by
  obtain ⟨D,k,hD⟩ := p
  exact hf.thenRun (((hf.length.add ht).add (Poly.const c 2)).pow k)
    fun a => hD (F a) (hn a) (hr a) (hs a)

variable [ListOps]

theorem Published.negative (p : Published R) (hn : N c n) (hA : ReadyMatrix c A)
    (hn' : ∀ a, 2 ≤ n a) (h₀ : ∀ a, ((A a).map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    Fast c (fun a => [R.pk (PK.negative (A a))]) := by
  have ho : N c (fun _ => 1) := Fast.const c (Binary.unary 1)
  refine Published.pk_run p.pk (F := fun a => PK.negative (A a)) hn' (fun _ => le_rfl)
    (fun a _ => h₀ a) (Fast.pkCode_ready hn ho ?_) ?_
  · refine Fast.tabulate (ho.fin.prod (Enum.bool c)) _ ?_
    intro β d r hr i hi
    exact (hA.pull hr).pair (Q.const d (-1))
  · exact (hn.poly.pow 2).mono fun a =>
      Nat.pow_le_pow_right (by have := hn' a; omega) (min_le_left _ _)

theorem Published.primal {ans : ∀ {n r : ℕ}, PK.System n r → Bool} (p : PKTime ans)
    (hn : N c n) (hm : N c m)
    (hb : ReadyVector c b) (hX : ReadyFamily c X)
    (hn' : ∀ a, 2 ≤ n a) (hm' : ∀ a, 1 ≤ m a)
    (hX' : ∀ a i, (realTuple (X a) i).IsHermitian)
    (ht : Poly c (fun a => (n a) ^ min (2 * m a) (n a ^ 2))) :
    Fast c (fun a => [ans (primalSystem (b a) (X a))]) := by
  refine Published.pk_run p (F := fun a => primalSystem (b a) (X a)) hn' hm' ?_
    (Fast.pkCode_ready hn hm ?_) ht
  · exact fun a s => (PK.primal_sized (0 : Matrix (Fin (n a)) _ ℚ) (b a) (X a) (hX' a) s).1
  refine Fast.tabulate (hm.fin.prod (Enum.bool c)) _ ?_
  intro β d r hr i hi
  have hx := (hX.pull hr).get hi.fst
  have hy := (hb.pull hr).get hi.fst
  have hz : ReadyMatrix d (fun u => -X (r u) (i u).1) := by
    refine assembleMatrix (hn.fin.pull hr) _ ?_
    intro γ e s hs j k hj hk
    exact ((hx.pull hs).get hj hk).neg
  refine (Fast.cond (b := fun u => (i u).2) hi.snd (hx.pair hy) (hz.pair hy.neg)).congr ?_
  intro u
  simp only [primalSystem]
  split <;> rfl

omit [ListOps] in
theorem Published.dual [DualOps] {ans : ∀ {n m : ℕ}, QE.System n m → Bool} (p : QETime ans)
    (hn : N c n) (hm : N c m)
    (hA : ReadyMatrix c A) (hX : ReadyFamily c X)
    (hn' : ∀ a, 2 ≤ n a) (hm' : ∀ a, 1 ≤ m a)
    (ht : Poly c (fun a => n a ^ m a)) :
    Fast c (fun a => [ans (dualSystem (A a) (X a))]) := by
  have hg : Poly c (fun a => (n a + 1) ^ (m a + 1)) := by
    refine (ht.pow 4).mono fun a => ?_
    have h₁ := hn' a
    have h₂ := hm' a
    calc
      _ ≤ (n a ^ 2) ^ (m a + 1) :=
        Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ _ := by rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  let Y := fun a => QE.interpolate (QE.sampleBuffer (A a) (X a))
  have hw : Fast c (fun a => qeCode (Y a)) :=
    hn.pair (hm.pair (dualBuffer_fast hn hm hA hX hg))
  obtain ⟨D,k,hD⟩ := p
  refine hw.thenRun (M := D) (((hw.length.add ht).add (Poly.const c 2)).pow k) ?_
  intro a
  have he : QE.readout (Y a) = dualSystem (A a) (X a) := QE.readout_interpolate _ _
  have hdeg (i) : (QE.readout (Y a) i).totalDegree ≤ n a := by
    rw [he]
    exact (QE.dual_sized (A a) 0 (X a) (by have := hn' a; omega) (hm' a) i).1
  have hr := hD (Y a) (hn' a) (hm' a) hdeg
  rw [he] at hr
  exact hr

end SmoothedSDP.Uniform
