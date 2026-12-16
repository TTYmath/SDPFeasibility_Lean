import SmoothedSDP.XRecord
import SmoothedSDP.XTail

/-!
# Ordinary variables for the second test

Use symmetric coordinates G in the dual basis of the pivot factor.
One box side per independent entry encodes every later truncation bound.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Scales

variable {n m N s i a c : ℕ}

abbrev XOrd (n a : ℕ) := Option (Trail n a)

def gIndex (a : ℕ) (i j : Fin n) (h : a ≤ (min i j).val) : Trail n a :=
  ⟨(min i j, max i j),h,min_le_max⟩

def gBlock (x : XOrd n a → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : a ≤ (min i j).val then x (some (gIndex a i j h)) else 0

def restrictG (hac : a ≤ c) (x : XOrd n a → ℝ) : XOrd n c → ℝ
  | none => x none
  | some p => x (some ⟨p.val,hac.trans p.property.1,p.property.2⟩)

def gError (N s m i : ℕ) :=
  (precisionBase N ^ (s - stageNat s (depth m) (i+1) - 4))⁻¹

namespace XShape
variable (k : XShape n m)

def sides (N s : ℕ) (j : Fin n) : Set ℝ :=
  {b | b = (n : ℝ)^2 ∨ ∃ l < levels m, j.val < k.a l ∧ b = gError N s m l}

def gSide (N s i : ℕ) : XOrd n (k.a i) → ℝ
  | none => contactScale N
  | some p => sInf (k.sides N s p.val.1)

theorem sides_below (N s : ℕ) (j : Fin n) : BddBelow (k.sides N s j) := by
  refine ⟨0,?_⟩
  rintro b (rfl|⟨l,_,_,rfl⟩)
  · exact sq_nonneg _
  · exact inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le _)

theorem restrictG_le {x : XOrd n (k.a i) → ℝ} (hx : ∀ p, |x p| ≤ k.gSide N s i p) :
    ∀ p, |restrictG (k.mono (Nat.le_succ i)) x p| ≤ k.gSide N s (i+1) p := by
  rintro (_|p)
  · exact hx none
  · exact hx (some ⟨p.val,(k.mono (Nat.le_succ i)).trans p.property.1,p.property.2⟩)

theorem restrictG_delta {x : XOrd n (k.a i) → ℝ} (hi : i + 1 < levels m)
    (hx : ∀ p, |x p| ≤ k.gSide N s i p) (j l : Fin n) :
    |(gBlock (restrictG (k.mono (Nat.le_succ i)) x) - gBlock x) j l| ≤ gError N s m (i+1) := by
  have h0 : 0 ≤ gError N s m (i+1) :=
    inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le _)
  rw [Matrix.sub_apply,gBlock,gBlock,of_apply,of_apply]
  by_cases hc : k.a (i+1) ≤ (min j l).val
  · rw [dif_pos hc, dif_pos ((k.mono (Nat.le_succ i)).trans hc)]
    change |x _ - x _| ≤ _
    simpa only [restrictG,gIndex,sub_self,abs_zero] using h0
  rw [dif_neg hc]
  split
  · rename_i ha
    rw [zero_sub,abs_neg]
    exact (hx _).trans (csInf_le (k.sides_below _ _ _)
      (Or.inr ⟨_,hi,lt_of_not_ge hc,rfl⟩))
  · simpa using h0

variable {H Y : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)}

def trueG (i : ℕ) (P : XPivot H τ) (Y : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    XOrd n (k.a i) → ℝ
  | none => u
  | some p => P.G Y p.val.1 p.val.2

theorem trueG_eq (i : ℕ) (P : XPivot H τ) (u : ℝ) (hY : Y.IsSymm) :
    gBlock (k.trueG i P Y u) = P.tailG Y (k.a i) := by
  ext j l
  simp only [gBlock,XPivot.tailG,Matrix.of_apply]
  by_cases h : j ≤ l
  · simp [min_eq_left h, gIndex,trueG,max_eq_right h,
      show k.a i ≤ j.val ∧ k.a i ≤ l.val ↔ k.a i ≤ j.val by omega]
  · have h' := le_of_not_ge h
    have he : P.G Y l j = P.G Y j l := congrFun (congrFun (P.G_symm hY).eq j) l
    simp [min_eq_right h',gIndex,trueG,max_eq_left h',he,
      show k.a i ≤ j.val ∧ k.a i ≤ l.val ↔ k.a i ≤ l.val by omega]

theorem trueG_le (P : XPivot H τ) (fit : k.Fits N s H τ) (hn : 3 ≤ n)
    (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hs : n ^ 100 ≤ s)
    (hY : ∀ a b, |Y a b| ≤ 1)
    (hf : Real.sqrt (∑ j, ∑ l, (H * Y) j l ^ 2) ≤ (precisionBase N ^ (s - 3))⁻¹)
    {u : ℝ} (hu : |u| ≤ contactScale N) (i : ℕ) :
    ∀ p, |k.trueG i P Y u p| ≤ k.gSide N s i p := by
  rintro (_|p)
  · exact hu
  change |P.G Y p.val.1 p.val.2| ≤ sInf _
  refine le_csInf ⟨_,Or.inl rfl⟩ ?_
  rintro _ (rfl|⟨l,hl,hlt,rfl⟩)
  · exact P.G_bound Y hY _ _
  · have hbig := stage_complement hn hm hmn hs (i := l+1) hl
    have hlt' := (k.lo i).trans p.property.1
    exact P.G_small hnN hf (by omega : 4 ≤ s - stageNat s (depth m) (l+1))
      _ _ (fit.2.2 l hl (lt_of_le_of_lt hlt' hlt) _ hlt)

end XShape
end SmoothedSDP.Lattice
