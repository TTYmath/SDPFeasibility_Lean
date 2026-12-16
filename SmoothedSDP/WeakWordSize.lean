import SmoothedSDP.DetEncoding
import SmoothedSDP.UniformSliceCode
import SmoothedSDP.SlackCostBase

/-!
# Length of a weak-optimization call

The indexed word includes the center, all equality data, the objective,
the radii and the precision. A single polynomial accounts for the keys
and delimiters in this encoding, independently of the chosen index types.
-/

namespace SmoothedSDP.Uniform
open Tape

namespace WeakEncoding

/-- The context indexes numerical size bounds only, so its polynomial
exponents are independent of the dimensions and the particular codes. -/
private def sizes : Ctx {s : ℕ // 2 ≤ s} where
  input _ := []
  size s := s.val
  two s := s.property
  bound := ⟨0, fun _ => Nat.zero_le _⟩

private def budget (s : ℕ) :=
  let N := 16 * (s + 1)
  let M := Dense.allowance N (Dense.allowance N s)
  2 * (s + 1) + 1 + 2 * (M + Dense.allowance N M + Dense.allowance N s + M + s + s) + 6

private theorem budget_poly : Poly sizes (fun a => budget a.val) := by
  have s := Poly.size sizes
  have u := s.add (Poly.const sizes 1)
  have N := (Poly.const sizes 16).mul u
  have R := Dense.allowance_poly N s
  have M := Dense.allowance_poly N R
  have B := ((((M.add (Dense.allowance_poly N M)).add R).add M).add s).add s
  have t := Poly.const sizes 2
  exact (((t.mul u).add (Poly.const sizes 1)).add (t.mul B)).add (Poly.const sizes 6)

private theorem polynomial (d : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ ∀ s : ℕ, 2 ≤ s → budget s + (budget s + 2) ^ d ≤ s ^ h := by
  obtain ⟨b, hb⟩ := budget_poly.add ((budget_poly.add (Poly.const sizes 2)).pow d)
  refine ⟨b + 1, by omega, fun s hs => ?_⟩
  exact (hb ⟨s, hs⟩).trans (Nat.pow_le_pow_right (by exact le_trans (by decide) hs) (by omega))

variable {I J : Type} [Fintype I] [Fintype J]

private theorem term_le (f : I → ℕ) (i : I) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem entry_le (A : Matrix J J ℚ) (i j : J) :
    ratBinarySize (A i j) ≤ Weak.matrixBits A :=
  (term_le (fun j => ratBinarySize (A i j)) j).trans
    (term_le (fun i => ∑ j, ratBinarySize (A i j)) i)

variable [Code I] [Code J]

private theorem length_le (S : Weak.Slice I J) (k : ℕ) {s : ℕ}
    (hi : ∀ i : I, (word i).length ≤ 16 * (Fintype.card I + 1))
    (hj : ∀ j : J, (word j).length ≤ 16 * (Fintype.card J + 1))
    (hI : Fintype.card I ≤ s) (hJ : Fintype.card J ≤ s) (hS : S.bits ≤ s) (hk : k ≤ s) :
    (pair (Binary.unary k) (slice S)).length ≤ budget s := by
  let N := 16 * (s + 1)
  have hI' : Fintype.card I ≤ N := by unfold N; omega
  have hJ' : Fintype.card J ≤ N := by unfold N; omega
  have hi' (i : I) : (word i).length ≤ N :=
    (hi i).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hI _))
  have hj' (j : J) : (word j).length ≤ N :=
    (hj j).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hJ _))
  have hm (A : Matrix J J ℚ) (h : Weak.matrixBits A ≤ s) :
      (mat A).length ≤ Dense.allowance N (Dense.allowance N s) :=
    Dense.matrix_le A hJ' hj' fun i j => (entry_le A i j).trans h
  unfold Weak.Slice.bits at hS
  have he (i : I) : Weak.matrixBits (S.lhs i) + ratBinarySize (S.rhs i) ≤ s :=
    (term_le (fun i => Weak.matrixBits (S.lhs i) + ratBinarySize (S.rhs i)) i).trans (by omega)
  have hC := hm S.center (by omega)
  have hO := hm S.objective (by omega)
  have hL := Dense.table_le (fun i => mat (S.lhs i)) hI' hi'
    (fun i => hm _ ((Nat.le_add_right _ _).trans (he i)))
  have hR := Dense.table_le (fun i => Binary.rational (S.rhs i)) (b := s) hI' hi'
    (fun i => by rw [Binary.rational_length]; exact (Nat.le_add_left _ _).trans (he i))
  simp only [budget, slice, pack_cons, pair_length, Binary.unary, List.length_append,
    List.length_replicate, List.length_cons, pack_nil, List.length_nil, Binary.rational_length]
  unfold N at hC hO hL hR
  omega

end WeakEncoding

theorem weakWordSize (d : ℕ) : ∃ h : ℕ, 1 ≤ h ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] [Code I] [Code J] (S : Weak.Slice I J) (k : ℕ),
      (∀ i : I, (word i).length ≤ 16 * (Fintype.card I + 1)) →
      (∀ j : J, (word j).length ≤ 16 * (Fintype.card J + 1)) →
      let w := pair (Binary.unary k) (slice S)
      w.length + (w.length + 2) ^ d ≤
        (S.bits + Fintype.card I + Fintype.card J + S.ratioBits + k + 1) ^ h := by
  obtain ⟨h, hh, hp⟩ := WeakEncoding.polynomial d
  refine ⟨h, hh, ?_⟩
  intro I J _ _ _ _ S k hi hj
  let s := S.bits + Fintype.card I + Fintype.card J + S.ratioBits + k + 1
  have hs : 2 ≤ s := by unfold s Weak.Slice.bits; omega
  have hw := WeakEncoding.length_le S k (s := s) hi hj (by unfold s; omega)
    (by unfold s; omega) (by unfold s; omega) (by unfold s; omega)
  exact (Nat.add_le_add hw (Nat.pow_le_pow_left (Nat.add_le_add_right hw 2) d)).trans (hp s hs)

end SmoothedSDP.Uniform
