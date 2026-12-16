import SmoothedSDP.UniformMaximum

/-! Computing the scale and the preliminary test from rational data. -/
namespace SmoothedSDP.Uniform
open Tape Finset

theorem faceEstimate_le {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℚ) (q : ℚ) :
    faceEstimate v ≤ q ↔ ∀ i, v i ≤ q := by simp [faceEstimate,sup'_le_iff]

theorem bound_eq {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m) :
    faceC A b X = max 1 (max (faceEstimate fun i => |b i|)
      (max (faceEstimate fun i => faceEstimate fun j => |A i j|)
        (faceEstimate fun l => faceEstimate fun i => faceEstimate fun j => |X l i j|))) := by
  let s : Finset ℚ :=
    insert 1 ((univ.image fun i => |b i|) ∪
      (univ.image fun p : Fin n × Fin n => |A p.1 p.2|) ∪
      (univ.image fun p : Fin m × Fin n × Fin n => |X p.1 p.2.1 p.2.2|))
  change s.max' ⟨1,mem_insert_self _ _⟩ = _
  apply eq_of_forall_ge_iff
  intro q
  rw [Finset.max'_le_iff]
  simp only [s, forall_mem_insert,forall_mem_union, forall_mem_image, mem_univ, true_implies,
    Prod.forall, max_le_iff, faceEstimate_le, and_assoc]

theorem check_zero {m : ℕ} [NeZero m] (b : Fin m → ℚ) :
    decide (∀ i, b i = 0) = decide (faceEstimate (fun i => |b i|) ≤ 0) := by
  simp [faceEstimate_le]

variable {α : Type} {c : Ctx α} {n m : α → ℕ}
  {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ} {X : ∀ a, RatTuple (n a) (m a)}
  [∀ a, NeZero (n a)] [∀ a, NeZero (m a)] [Basic] [Closure]

omit [∀ a, NeZero (n a)] in
theorem Q.vectorMax (hm : N c m) (hb : ReadyVector c b) :
    Q c (fun a => faceEstimate fun i => |b a i|) := by
  refine Q.maximum hm.fin _ ?_
  intro β d r hr i hi
  exact ((hb.pull hr).get hi).abs

omit [∀ a, NeZero (m a)] in
theorem Q.matrixMax (hn : N c n) (hA : ReadyMatrix c A) :
    Q c (fun a => faceEstimate fun i => faceEstimate fun j => |A a i j|) := by
  refine Q.maximum hn.fin _ ?_
  intro β d r hr i hi
  refine Q.maximum (hn.fin.pull hr) _ ?_
  intro γ e s hs j hj
  exact ((hA.pull (hr.trans hs)).get (hi.pull hs) hj).abs

theorem scale (hn : N c n) (hm : N c m) (hA : ReadyMatrix c A)
    (hb : ReadyVector c b) (hX : ReadyFamily c X) :
    Q c (fun a => faceD (A a) (b a) (X a)) := by
  have hv := Q.vectorMax hm hb
  have ha := Q.matrixMax hn hA
  have hx : Q c (fun a => faceEstimate fun l => faceEstimate fun i =>
      faceEstimate fun j => |X a l i j|) := by
    refine Q.maximum hm.fin _ ?_
    intro β d r hr l hl
    exact Q.matrixMax (hn.pull hr) ((hX.pull hr).get hl)
  have hc : Q c (fun a => faceC (A a) (b a) (X a)) := by
    simp only [bound_eq]
    exact (Q.const c 1).max (hv.max (ha.max hx))
  exact (((Q.const c 4).mul hn.rat).mul (hm.rat.add (Q.const c 1))).mul hc

omit [∀ a, NeZero (n a)] in
theorem Published.quick [ListOps] {h : ℕ} {R : Responses h} (p : Published R)
    (hn : N c n) (hm : N c m) (hA : ReadyMatrix c A) (hb : ReadyVector c b)
    (hn' : ∀ a, 2 ≤ n a) (h₀ : ∀ a, ((A a).map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (dual : Bool) :
    Fast c (fun a => [PK.quick (A a) (b a) R.full.pk dual]) := by
  cases dual with
  | false =>
    have ht := (Q.const c 0).lt (Q.vectorMax hm hb)
    refine (ht.cond (Fast.const c [false]) (Fast.const c [true])).congr ?_
    intro a
    simp only [PK.quick, Bool.false_eq_true, if_false, check_zero, decide_eq_true_eq]
    split
    · next hq => simp [hq.not_ge]
    · next hq => simp [not_lt.mp hq]
  | true =>
    have ht := p.negative hn hA hn' h₀
    refine (ht.cond (Fast.const c [false]) (Fast.const c [true])).congr ?_
    intro a
    change (if R.pk (PK.negative (A a)) then [false] else [true]) = [!(R.pk (PK.negative (A a)))]
    cases R.pk (PK.negative (A a)) <;> rfl

end SmoothedSDP.Uniform
