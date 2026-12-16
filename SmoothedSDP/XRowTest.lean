import SmoothedSDP.XRowPoly
import SmoothedSDP.XRowBounds
import SmoothedSDP.VectorBounds
import SmoothedSDP.XSkip
import SmoothedSDP.ColumnCondition

/-!
# Applying Lemma 10 to the reverse vector test

The free variables at band i are u and the entries of the symmetric
tail. The distinguished coordinates are x₀ in its fixed space and t.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix MvPolynomial Contact Scales Multi

variable {n m N s e ℓ : ℕ} {β : ℝ}

abbrev XSample (n ℓ : ℕ) := Fin (triangleDim n) → Fin (secondWidth (2 ^ ℓ))

def xSampleMat (z : XSample n ℓ) : Matrix (Fin n) (Fin n) ℝ :=
  ordinary fun j => ((z j).val : ℝ)

theorem xSampleMat_bound (hℓ : ℓ ≤ N) (z : XSample n ℓ) (i j : Fin n) :
    |xSampleMat z i j| ≤ inputBudget N :=
  vectorRows_entry_bound (r := 1) hℓ (fun _ => z) 0 i j

namespace XBasis
variable (D : XBasis n (e + 1)) (k : XShape n m) (N s ℓ : ℕ) (h : ℝ)
  (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (δ : Matrix (Fin (m - e)) (Fin m) ℝ)

def row (i : ℕ) (p : D.Params k N s h i) (l : Fin (m - e)) (z : XSample n ℓ) :=
  xRow V b (δ l) (D.lift p.val.1 p.val.2) (p.val.2 none) (xSampleMat z)

theorem describe (hn : 3 ≤ n) (hmn : m ≤ n ^ 2) (he : e < m)
    (i : ℕ) (hd : k.h i + e + 2 < m - e) :
    Description (uniformRows (m - e) (XSample n ℓ)) (D.row k N s ℓ h V b δ i)
      (k.h i + e + 2) n (levels m) 10 (e + 1) := by
  refine box_description _ _ _ _ _ (D.q ^ 2)
    (fun l z j => D.poly V b (δ l) (xSampleMat z) (Pi.single j 1))
    ?_ hd (levels_pos m) (by decide) ?_ (D.guards_degree h hn) ?_ ?_ ?_ ?_
  · simp only [XOrd,Fintype.card_option,XShape.h]
    omega
  · rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    have h3 : 4 * n ^ 2 ≤ n ^ 10 := by
      rw [show 10 = 8 + 2 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 3 ^ 8).trans (Nat.pow_le_pow_left hn _))
    rw [← sq]
    omega
  · exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ D.hq).trans (degree hn))
  · exact fun _ _ _ => (D.poly_degree _ _ _ _ _).trans (degree hn)
  · intro p
    rw [map_pow]
    exact pow_ne_zero _ (D.den_ne p)
  · exact fun p _ _ => D.linear_coeff _ _ _ _ _ _ (D.den_ne p)

theorem hit_bound (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (he : e < m)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hs : n ^ 100 ≤ s)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hβ : 0 ≤ β) (hle : β ≤ m)
    (hV : ∀ j i l, |V j i l| ≤ inputBudget N) (hd : ∀ l j, |δ l j| ≤ 1) :
    Grid.prob (k.HitP N s ((2 : ℝ) ^ ℓ) (D.row k N s ℓ h V b δ) β) ≤
      k.rateP e ((2 : ℝ) ^ ℓ) β := by
  letI : NeZero (secondWidth (2 ^ ℓ)) := ⟨(secondWidth_pow_pos ℓ).ne'⟩
  apply k.hitP_bound N s _ _ hn hm hmn he hs hW hβ hle
    (fun i _ _ => D.describe k N s ℓ h V b δ hn hmn he i)
  intro i hi _ q
  refine ⟨D.cut q,fun l z => ?_⟩
  have hs' := stage_complement hn (by omega : 2 ≤ m) hmn hs (i := i+1+1) hi
  apply xRow_transfer hnN hmN (one_le_pow₀ one_le_two)
    (pow_le_pow_right₀ one_le_two hℓ) hs' hV (xSampleMat_bound hℓ z) (hd l) _ b (q.val.2 none)
  intro a c
  refine (D.cut_bound q hnN hi (by omega) a c).trans ?_
  exact inv_anti₀ (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)
    (pow_le_pow_right₀ (precisionBase_gt_one N).le (by omega))

end XBasis
end SmoothedSDP.Lattice
