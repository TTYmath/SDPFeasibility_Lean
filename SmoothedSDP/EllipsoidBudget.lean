import SmoothedSDP.EllipsoidSize
import SmoothedSDP.DetEncoding

/-!
# Encoded length of a rounded ellipsoid state

Each record retains the input and the unary size parameter alongside the
current center and matrix. The table bounds account for repeated index
words, including row and column labels in the matrix.
-/

namespace SmoothedSDP.Ellipsoid
open Tape Uniform

def record {K : Type} [Code K] (x : W) (b : ℕ) (s : State K) : W :=
  pair x (pair (Binary.unary b) (pair (table (fun i => Binary.rational (s.z i))) (mat s.A)))

def budget (N : ℕ) : ℕ :=
  let row := Dense.allowance N (stateBits N N)
  2 * N + 1 + (2 * (N + 1) + 1 + (2 * row + 1 + Dense.allowance N row))

private theorem bits_poly {α : Type} {c : Ctx α} {N : α → ℕ} (h : Poly c N) :
    Poly c (fun a => stateBits (N a) (N a)) := by
  have h₁ := Poly.const c 1
  have h₂ := Poly.const c 2
  have hh : Poly c (fun a => height (N a)) := h₂.mul (h.add h₁)
  have hs : Poly c (fun a => steps (N a) (N a)) :=
    ((Poly.const c 32768).mul h).mul (((hh.add (h₂.mul h)).mul h).add h₁)
  have hp : Poly c (fun a => precision (N a) (N a)) :=
    (hs.add (Poly.const c 23)).add ((Poly.const c 3).mul h)
  exact (Poly.const c 16).mul ((hp.add ((hh.add hs).add h₁)).add h₁)

theorem budget_poly {α : Type} {c : Ctx α} {N : α → ℕ} (h : Poly c N) :
    Poly c (fun a => budget (N a)) := by
  have hw := Dense.allowance_poly h (bits_poly h)
  have h₁ := Poly.const c 1
  have h₂ := Poly.const c 2
  exact ((h₂.mul h).add h₁).add (((h₂.mul (h.add h₁)).add h₁).add
    (((h₂.mul hw).add h₁).add (Dense.allowance_poly h hw)))

theorem record_length {K : Type} [Code K] [Fintype K] [DecidableEq K]
    {x : W} {N b t : ℕ} {g : (K → ℚ) → K → ℚ}
    (hx : x.length ≤ N) (hb : b ≤ N) (hn : Fintype.card K ≤ N)
    (hk : ∀ i : K, (word i).length ≤ N)
    (ht : t ≤ steps (Fintype.card K) b) (hs : Bounds b t (run b g t)) :
    (record x b (run b g t)).length ≤ budget N := by
  have hbits : stateBits (Fintype.card K) b ≤ stateBits N N := by
    unfold stateBits precision steps periods height
    gcongr
  obtain ⟨hz,hA⟩ := state_size ht hs
  have hv := Dense.table_le (fun i => Binary.rational ((run b g t).z i)) hn hk
    (b := stateBits N N) (fun i => by rw [Binary.rational_length]; exact (hz i).trans hbits)
  have hm := Dense.matrix_le (run b g t).A hn hk (fun i j => (hA i j).trans hbits)
  simp only [record, pair_length, Binary.unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, budget]
  omega

end SmoothedSDP.Ellipsoid
