import SmoothedSDP.HighGrid
import SmoothedSDP.Translation

/-!
# From integer translations to the high-profile bound

This isolates the construction needed from Appendix C. A translation
record specifies the pivot choices, orientations and integer scales. The
digits, enlargement cost, and label ratio are fixed here. Injectivity follows
from the one-step collision hypotheses, including for a variable number of steps.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Finset Real Lattice

abbrev ArrayZ (m d : ℕ) := Matrix (Fin m) (Fin d) ℤ
abbrev Letter (m d Q : ℕ) := Fin (8*m*d) × Fin Q
abbrev Word (m d Q s : ℕ) := Fin (s+1) → Letter m d Q

variable {n m d Q s W : ℕ} {Ω : Type}

def scaleQ (l : Letter m d Q) : ℝ := (l.2.val : ℝ) + 1
def rootW (W : ℕ) := (W : ℝ) ^ (1 / 100 : ℝ)
def digits (W : ℕ) (l : Letter m d Q) := ⌈rootW W ^ 18 * scaleQ l ^ 2⌉₊
def reach (W : ℕ) := ⌊(W : ℝ) ^ (97 / 100 : ℝ)⌋₊

/-- Concrete information for one nonempty record. A bound on the
translation and the local recovery argument suffice. -/
def Encodes (base : Ω → ArrayZ m d) (W : ℕ) (r : Word m d Q s) (S : Finset Ω) : Prop :=
  ∃ (a b : Fin (s+1) → ℕ)
    (c : ↥S → ∀ i, EuclideanSpace ℝ (Fin (a i)))
    (g : ↥S → ∀ i, EuclideanSpace ℝ (Fin (b i)))
    (D : (∀ i, EuclideanSpace ℝ (Fin (a i))) → (∀ i, EuclideanSpace ℝ (Fin (b i))) →
      (∀ i, Fin (digits W (r i))) → ArrayZ m d),
    (∀ u j i l, |D (c u) (g u) j i l| ≤ (reach W : ℤ)) ∧
    ∀ u v j l, base u.val + D (c u) (g u) j = base v.val + D (c v) (g v) l →
      ∀ i, (∀ t < i, c u t = c v t ∧ g u t = g v t ∧ j t = l t) →
      Nonempty (Collision (c u i) (c v i) (g u i) (g v i) (j i).val (l i).val)

theorem encodes_count {base : Ω → ArrayZ m d} {r : Word m d Q s} {S : Finset Ω}
    (he : Encodes base W r S) (hi : Function.Injective base)
    (hb : ∀ u i j, 0 ≤ base u i j ∧ base u i j < (W : ℤ))
    (hs : 4 * m * d * reach W ≤ W) :
    S.card * (∏ i, digits W (r i)) ≤ 2 * W ^ (m*d) := by
  obtain ⟨a,b,c,g,D,hD,hstep⟩ := he
  have hmem (u : ↥S) (j) : base u.val + D (c u) (g u) j ∈ expandedGrid m d W (reach W) := by
    apply mem_expandedGrid.mpr
    intro i t
    have ht := abs_le.mp (hD u j i t)
    have hu := hb u.val i t
    rw [Matrix.add_apply]
    omega
  have h := record_bound (fun i => digits W (r i)) (fun u : ↥S => base u.val)
    (hi.comp Subtype.val_injective) c g D (expandedGrid m d W (reach W)) hmem hstep
  simpa only [Fintype.card_coe] using h.trans (expandedGrid_bound hs)

theorem letter_size (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ)) :
    15 * (Fintype.card (Fin (8*m*d)) : ℝ) ≤ rootW W ^ 9 := by
  have h120 : 120 ≤ n ^ 5 := (by decide : 120 ≤ 3 ^ 5).trans (Nat.pow_le_pow_left hn _)
  have h : 15 * (8*m*d) ≤ n ^ 9 := by
    calc
      _ = 120 * m * d := by ring
      _ ≤ n ^ 5 * n ^ 2 * n ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h120 hm) hd
      _ = _ := by ring
  rw [Fintype.card_fin]
  refine le_trans (by exact_mod_cast h : (15:ℝ) * ↑(8*m*d) ≤ (n:ℝ)^9) ?_
  rw [rootW, ← rpow_mul_natCast (Nat.cast_nonneg _)]
  refine le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num))
  rw [← rpow_natCast_mul (Nat.cast_nonneg _), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)

theorem one_density {base : Ω → ArrayZ m d} {r : Word m d Q s} {S : Finset Ω}
    (he : S.Nonempty → Encodes base W r S) (hi : Function.Injective base)
    (hb : ∀ u i j, 0 ≤ base u i j ∧ base u i j < (W : ℤ))
    (hw : 0 < (W : ℝ)) (hs : 4 * m * d * reach W ≤ W) :
    ((S.card : ℝ) / (W : ℝ) ^ (m*d)) *
      (∏ i, (rootW W ^ 18 * scaleQ (r i) ^ 2)) ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  have hc := encodes_count (he h) hi hb hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => by positivity) (fun i _ => Nat.le_ceil _)) (Nat.cast_nonneg _)) ?_
  exact_mod_cast hc

/-- Uniform counting once the retained array sets have been assigned to
records. The explicit factor two in coverage allows discarding half. -/
def Cover (base : Ω → ArrayZ m d) (W : ℕ) (x : ℝ) (S : Finset Ω) : Prop :=
  ∃ (N Q : ℕ) (T : (s : ℕ) → Word m d Q s → Finset Ω),
    S.card ≤ 2 * ∑ s ∈ range N, ∑ r, (T s r).card ∧
    ∀ s r, (T s r).Nonempty →
      x ≤ ∑ i, (Real.logb W (scaleQ (r i)) + 18 / 100) ∧ Encodes base W r (T s r)

theorem Cover.bound {base : Ω → ArrayZ m d} {S : Finset Ω} {x : ℝ}
    (h : Cover base W x S) (hi : Function.Injective base)
    (hb : ∀ u i j, 0 ≤ base u i j ∧ base u i j < (W : ℤ))
    (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ)) (hx : 0 ≤ x) :
    (S.card : ℝ) / (W : ℝ) ^ (m*d) ≤ (W : ℝ) ^ (-x / 360) := by
  obtain ⟨N,Q,T,hcover,ht⟩ := h
  have h1 : 1 < (W : ℝ) := (one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega))
    (by decide : 1000 ≠ 0)).trans_le hw
  have hw₀ := zero_lt_one.trans h1
  have hH : 0 < rootW W := Real.rpow_pos_of_pos hw₀ _
  have hsize := expandedGrid_size hn hm hd hw
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg W) (97 / 100 : ℝ)))
  let p := fun s r => ((T s r).card : ℝ) / (W : ℝ) ^ (m*d)
  refine record_tail (H := rootW W) (α := Letter m d Q) N h1 rfl hx scaleQ
    (fun _ => by unfold scaleQ; positivity) (label_ratio Q hH (letter_size hn hm hd hw))
    p (fun _ _ => by unfold p; positivity) ?_ ?_ ?_
  · simp only [p,← Finset.sum_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hcover
  · intro s r hp
    refine (ht s r ?_).1
    by_contra! hn
    exact hp (by simp [p,hn])
  · intro s r
    exact one_density (fun hne => (ht s r hne).2) hi hb hw₀ hsize

end SmoothedSDP.Translation
