import SmoothedSDP.UniformSliceMatrix

/-!
# Uniform parsing of an ordinary rational instance

The parser first extracts the dimensions. The rational entries are then
read by their row-major positions and tabulated in the indexed format.
The only natural number decodings requested in unary are bounded by the
length of the remaining input.
-/

namespace SmoothedSDP.Uniform
open Tape

namespace Layout

/-- A concatenation of exactly k rational words. -/
def Count (w : W) (k : ℕ) : Prop :=
  ∃ xs : List ℚ, xs.length = k ∧ w = xs.flatMap Binary.rational

/-- A block starting at rational position k (starting at zero). -/
def At (w : W) (k : ℕ) (u : W) : Prop :=
  ∃ v s, Count v k ∧ w = v ++ u ++ s

variable {k l m n : ℕ} {u v w : W}

theorem Count.nil : Count [] 0 := ⟨[], rfl, rfl⟩

theorem Count.single (q : ℚ) : Count (Binary.rational q) 1 :=
  ⟨[q], rfl, by simp⟩

theorem Count.append (h : Count u k) (g : Count v l) : Count (u ++ v) (k + l) := by
  obtain ⟨xs,rfl,rfl⟩ := h
  obtain ⟨ys,rfl,rfl⟩ := g
  exact ⟨xs ++ ys, List.length_append, (List.flatMap_append ..).symm⟩

theorem Count.length (h : Count w k) : k ≤ w.length := by
  obtain ⟨xs,rfl,rfl⟩ := h
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append,
      Binary.rational_length, ratBinarySize]
    omega

theorem At.self (w : W) : At w 0 w := ⟨[], [], Count.nil, by simp⟩

theorem At.before (h : At w k u) (g : Count v l) : At (v ++ w) (l + k) u := by
  obtain ⟨xs,ys,hx,rfl⟩ := h
  exact ⟨v ++ xs, ys, g.append hx, by simp only [List.append_assoc]⟩

theorem At.after (h : At w k u) (v : W) : At (w ++ v) k u := by
  obtain ⟨xs,ys,hx,rfl⟩ := h
  exact ⟨xs, ys ++ v, hx, by simp only [List.append_assoc]⟩

theorem At.trans (h : At w k v) (g : At v l u) : At w (k + l) u := by
  obtain ⟨xs,ys,hx,rfl⟩ := h
  exact (g.before hx).after _

theorem vector_count (f : Fin n → W) (hf : ∀ i, Count (f i) k) :
    Count (Binary.vector f) (n * k) := by
  induction n with
  | zero => rw [zero_mul]; exact Count.nil
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n * k) k]
    exact (hf 0).append (ih (fun i => f i.succ) (fun i => hf _))

theorem vector_at (f : Fin n → W) (hf : ∀ i, Count (f i) k) (i : Fin n) :
    At (Binary.vector f) (i.val * k) (f i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, zero_mul]
      exact (At.self (f 0)).after _
    | succ j =>
      rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm (j.val * k) k]
      exact (ih (fun i => f i.succ) (fun i => hf _) j).before (hf 0)

theorem row_count (f : Fin n → ℚ) :
    Count (Binary.vector (fun i => Binary.rational (f i))) n := by
  simpa only [Nat.mul_one] using
    vector_count _ (fun i : Fin n => Count.single (f i))

theorem row_at (f : Fin n → ℚ) (i : Fin n) :
    At (Binary.vector (fun j => Binary.rational (f j))) i.val (Binary.rational (f i)) := by
  simpa only [Nat.mul_one] using
    vector_at _ (fun j : Fin n => Count.single (f j)) i

theorem matrix_count (A : Matrix (Fin n) (Fin n) ℚ) : Count (Binary.mat A) (n * n) :=
  vector_count _ (fun i => row_count (A i))

theorem matrix_at (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    At (Binary.mat A) (i.val * n + j.val) (Binary.rational (A i j)) :=
  (vector_at _ (fun i => row_count (A i)) i).trans (row_at _ j)

variable (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

def payload := Binary.mat A ++ Binary.vector (fun i => Binary.rational (b i)) ++
  Binary.vector (fun i => Binary.mat (X i))

theorem split : Binary.encode A b X = Binary.natural n ++ (Binary.natural m ++ payload A b X) := by
  simp only [Binary.encode, payload, List.append_assoc]

theorem n_le : n ≤ (Binary.natural m ++ payload A b X).length := by
  have h₂ := (matrix_count A).length
  simp only [payload, List.length_append]
  nlinarith

theorem m_le : m ≤ (payload A b X).length := by
  have h₂ := (row_count b).length
  simp only [payload, List.length_append]
  omega

theorem fixed_at (i j : Fin n) :
    At (payload A b X) (i.val * n + j.val) (Binary.rational (A i j)) :=
  ((matrix_at A i j).after _).after _

theorem rhs_at (i : Fin m) :
    At (payload A b X) (n * n + i.val) (Binary.rational (b i)) :=
  ((row_at b i).before (matrix_count A)).after _

theorem varying_at (l : Fin m) (i j : Fin n) :
    At (payload A b X) (n * n + m + (l.val * (n * n) + (i.val * n + j.val)))
      (Binary.rational (X l i j)) :=
  ((vector_at _ (fun l => matrix_count (X l)) l).trans (matrix_at (X l) i j)).before
    ((matrix_count A).append (row_count b))

end Layout

/-- Standard primitives on arbitrary natural prefixes and streams of
rational words. No dimension-specific operation is needed. -/
class ReadOps : Prop where
  read : PolyRel fun x y => ∃ n : ℕ, ∃ t : W, x = Binary.natural n ++ t ∧
    n ≤ t.length ∧ y = Binary.unary n
  skip : PolyRel fun x y => ∃ n : ℕ, x = Binary.natural n ++ y
  entry : PolyRel fun x y => ∃ (s : W) (i : ℕ) (q : ℚ),
    x = pair s (Binary.unary i) ∧ Layout.At s i (Binary.rational q) ∧ y = Binary.rational q
  add : binaryRel Binary.unary Binary.unary (fun i j => Binary.unary (i+j))
  mul : binaryRel Binary.unary Binary.unary (fun i j => Binary.unary (i*j))

variable {α : Type} {c : Ctx α} {n m : α → ℕ} [Closure] [ReadOps]

theorem N.add (hn : N c n) (hm : N c m) : N c (fun a => n a + m a) :=
  Fast.binary (u := n) (v := m) ReadOps.add hn hm

theorem N.mul (hn : N c n) (hm : N c m) : N c (fun a => n a * m a) :=
  Fast.binary (u := n) (v := m) ReadOps.mul hn hm

omit [Closure] [ReadOps] in
theorem Key.val {i : ∀ a, Fin (n a)} (hi : Key c i) : N c (fun a => (i a).val) := hi

theorem Fast.entry {s : α → W} (h : Fast c s) (hk : N c n) {q : α → ℚ}
    (he : ∀ a, Layout.At (s a) (n a) (Binary.rational (q a))) : Q c q :=
  Fast.apply ReadOps.entry (h.pair hk) fun a => ⟨s a,n a,q a,rfl,he a,rfl⟩

variable {A₀ : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ} {X : ∀ a, RatTuple (n a) (m a)}

theorem parse_ready [Basic]
    (hx : Fast c (fun a => Binary.encode (A₀ a) (b a) (X a))) :
    N c n ∧ N c m ∧ ReadyMatrix c A₀ ∧ ReadyVector c b ∧ ReadyFamily c X := by
  let s (a : α) := Layout.payload (A₀ a) (b a) (X a)
  have hn : N c n := Fast.apply ReadOps.read hx fun a =>
    ⟨n a, _, Layout.split _ _ _, Layout.n_le _ _ _, rfl⟩
  have h₁ : Fast c (fun a => Binary.natural (m a) ++ s a) :=
    Fast.apply ReadOps.skip hx fun a => ⟨n a, Layout.split _ _ _⟩
  have hm : N c m := Fast.apply ReadOps.read h₁ fun a =>
    ⟨m a, s a, rfl, Layout.m_le _ _ _, rfl⟩
  have hs : Fast c s := Fast.apply ReadOps.skip h₁ fun a => ⟨m a,rfl⟩
  refine ⟨hn, hm, assembleMatrix hn.fin _ ?_, assembleVector hm.fin _ ?_, ?_⟩
  · intro β d r hr i j hi hj
    exact (hs.pull hr).entry ((hi.val.mul (hn.pull hr)).add hj.val)
      (fun z => Layout.fixed_at _ _ _ (i z) (j z))
  · intro β d r hr l hl
    exact (hs.pull hr).entry (((hn.mul hn).pull hr).add hl.val)
      (fun z => Layout.rhs_at _ _ _ (l z))
  · refine Fast.tabulate hm.fin (fun a l => mat (X a l)) ?_
    intro β d r hr l hl
    refine assembleMatrix (hn.fin.pull hr) _ ?_
    intro γ e t ht i j hi hj
    have hn' := hn.pull (hr.trans ht)
    have hoff := (((hn.mul hn).add hm).pull (hr.trans ht)).add
      (((hl.val.pull ht).mul (hn'.mul hn')).add ((hi.val.mul hn').add hj.val))
    exact (hs.pull (hr.trans ht)).entry hoff
      (fun z => Layout.varying_at _ _ _ (l (t z)) (i z) (j z))

end SmoothedSDP.Uniform
