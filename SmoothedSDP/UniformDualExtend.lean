import SmoothedSDP.UniformDualPrimitives
import SmoothedSDP.UniformSum
import SmoothedSDP.UniformDualLoop

/-!
# Extending a full grid by one digit

Take the product of the alphabet and the old grid. Each resulting
digit and tuple is converted to one indexed tuple by shifting all old
indices and adjoining the new digit at zero.
-/

namespace SmoothedSDP.Uniform.Grid
open Tape

def byLength {α : Type} (f : α → W) : Ctx α where
  input := f
  size a := (f a).length + 2
  two _ := by omega
  bound := ⟨1, fun _ => by rw [pow_one]; omega⟩

variable [Closure]

theorem remap {α β : Type} {c : Ctx α} {xs : α → List β} {i o : β → W}
    (hx : Fast c (fun a => pack ((xs a).map i))) (hf : Fast (byLength i) o) :
    Fast c (fun a => pack ((xs a).map o)) := by
  obtain ⟨M, k, h⟩ := hf
  obtain ⟨b, hb⟩ := (hx.length.add (Poly.const c 2)).pow k
  apply Fast.batch (M := M) (k := b) hx
  intro a
  have he (u : β) (hu : u ∈ xs a) : Runs M (i u) (c.size a ^ b) (o u) :=
    (h u).mono ((Nat.pow_le_pow_left (Nat.add_le_add_right
      (member_length (List.mem_map.mpr ⟨u, hu, rfl⟩ : i u ∈ (xs a).map i)) 2) k).trans (hb a))
  generalize xs a = ys at he ⊢
  induction ys with
  | nil => exact .nil
  | cons u ys ih =>
    exact .cons (he _ List.mem_cons_self) (ih fun v hv => he _ (List.mem_cons_of_mem _ hv))

def row (x : W × W) := pair x.1 x.2
def shift (x : W × W) := pair (true :: x.1) x.2
def rows {r l : ℕ} (p : Fin l → Fin r) :=
  (List.finRange l).map fun i => (word i, word (p i))

variable [Basic]

theorem shift_fast : Fast (byLength row) shift := by
  have h : Fast (byLength row) (fun x => pair x.1 x.2) := Fast.input _
  exact (Fast.cons (b := fun _ => true) (Fast.const _ [true]) h.first).pair h.second

omit [Basic] [Closure] in
theorem rows_pack {r l : ℕ} (p : Fin l → Fin r) :
    word p = pack ((rows p).map row) := by
  rw [rows, List.map_map]
  rfl

omit [Basic] [Closure] in
theorem cons_pack {r l : ℕ} (d : Fin r) (p : Fin l → Fin r) :
    word (Fin.cons d p : Fin (l + 1) → Fin r) =
      pair (pair (Binary.unary 0) (word d)) (pack ((rows p).map shift)) := by
  rw [rows_pack]
  have h (i : Fin l) : word i.succ = true :: word i := by
    change Binary.unary (i.val + 1) = true :: Binary.unary i.val
    simp [Binary.unary, List.replicate_succ]
  simp only [rows, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
    Fin.cons_zero, Fin.cons_succ, pack_cons, h]
  rfl

structure Extension where
  r : ℕ
  l : ℕ
  digit : Fin r
  tail : Fin l → Fin r

def fromPair (e : Extension) := pair (word e.digit) (word e.tail)
def toPoint (e : Extension) := word (Fin.cons e.digit e.tail : Fin (e.l + 1) → Fin e.r)

theorem extension_fast : Fast (byLength fromPair) toPoint := by
  have h : Fast (byLength fromPair) (fun a => pair (word a.digit) (word a.tail)) := Fast.input _
  have hs := remap (xs := fun a => rows a.tail)
    (h.second.congr fun a => rows_pack a.tail) shift_fast
  exact (((Fast.const _ (Binary.unary 0)).pair h.first).pair hs).congr
    (fun a => (cons_pack a.digit a.tail).symm)

def extensions (r l : ℕ) : List Extension :=
  ((List.finRange r).product (pointList r l)).map fun t => ⟨r, l, t.1, t.2⟩

def gridWords (r l : ℕ) := pack ((elems (Fin l → Fin r)).map word)
def stage (a : ℕ × ℕ) := pair (Binary.unary a.1) (gridWords a.1 a.2)

omit [Closure] [Basic] in
theorem extensions_from (r l : ℕ) :
    pack ((elems (Fin r × (Fin l → Fin r))).map word) =
      pack ((extensions r l).map fromPair) := by
  rw [extensions, List.map_map]
  rfl

omit [Closure] [Basic] in
theorem extensions_to (r l : ℕ) :
    pack ((extensions r l).map toPoint) = gridWords r (l + 1) := by
  change _ = pack ((pointList r (l + 1)).map word)
  rw [extensions, pointList, List.map_map, List.map_map]
  rfl

theorem stage_fast [ListOps] :
    Fast (byLength stage) (fun a => stage (a.1, a.2 + 1)) := by
  have h : Fast (byLength stage) (fun a => pair (Binary.unary a.1) (gridWords a.1 a.2)) :=
    Fast.input _
  have hr : N (byLength stage) Prod.fst := h.first
  have hg : Enum (byLength stage) (fun a => Fin a.2 → Fin a.1) := h.second
  have hs := remap (xs := fun a => extensions a.1 a.2)
    ((hr.fin.prod hg).congr fun a => extensions_from a.1 a.2) extension_fast
  exact hr.pair (hs.congr fun a => extensions_to a.1 a.2)

end SmoothedSDP.Uniform.Grid
