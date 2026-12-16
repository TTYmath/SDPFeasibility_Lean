import SmoothedSDP.PivotEvent
import SmoothedSDP.ReverseScale

/-!
# Coordinates for the ordinary variables of a reverse test

Only the positions strictly after the current band are free. One box
bound per position is enough to express all the prefix inequalities.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset

variable {n m e i s N : ℕ} {k : BandShape n m}

abbrev Later (k : BandShape n m) (i : ℕ) :=
  {p : Positions k // ¬ p.val.2.val < k.k (i+1)}

abbrev OrdinaryVars (k : BandShape n m) (i : ℕ) := Fin m ⊕ Unit ⊕ Later k i

theorem later_card (k : BandShape n m) (hi : i < levels m) :
    Fintype.card (Later k i) = k.total - coreSize n (k.k (i+1)) := by
  let E : {p : Positions k // p.val.2.val < k.k (i+1)} ≃ Core n (k.k (i+1)) :=
    { toFun := fun p => ⟨p.val.val,p.property,p.val.property.2⟩
      invFun := fun p => ⟨⟨p.val,p.property.1.trans_le (k.mono hi),p.property.2⟩,p.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Later
  rw [Fintype.card_subtype_compl, Fintype.card_congr E, card_Core (k.bounded _)]
  rw [card_Core (k.bounded _)]
  rfl

theorem ordinary_card (k : BandShape n m) (e : ℕ) (hi : 1 ≤ i) :
    e + Fintype.card (OrdinaryVars k (levels m - i)) = reverseDim k e i := by
  have hl : 0 < levels m := by unfold levels; omega
  unfold OrdinaryVars reverseDim
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    later_card k (by omega)]
  omega

private def covers (p : Positions k) :=
  (range (levels m)).filter fun b => p.val.2.val < k.k (b+1)

private theorem covers_nonempty (p : Positions k) : (covers p).Nonempty := by
  have hl : 0 < levels m := by unfold levels; omega
  refine ⟨levels m - 1, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel hl]
  exact p.property.1

def errorBound (N s : ℕ) (p : Positions k) :=
  (covers p).inf' (covers_nonempty p) (liftRadius N s m)

theorem errorBound_iff {a : ℝ} {p : Positions k} :
    |a| ≤ errorBound N s p ↔
      ∀ b < levels m, p.val.2.val < k.k (b+1) → |a| ≤ liftRadius N s m b := by
  simp only [errorBound, le_inf'_iff, covers, mem_filter, mem_range, and_imp]

def ordBound (k : BandShape n m) (N s i : ℕ) : OrdinaryVars k i → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => contactScale N) (fun p => errorBound N s p.val))

def packOrd (k : BandShape n m) (i : ℕ) (x : Fin m → ℝ) (t : ℝ) (η : Positions k → ℝ) :
    OrdinaryVars k i → ℝ :=
  Sum.elim x (Sum.elim (fun _ => t) (fun p => η p.val))

def ordX (y : OrdinaryVars k i → ℝ) (j : Fin m) := y (.inl j)
def ordT (y : OrdinaryVars k i → ℝ) := y (.inr (.inl ()))
def ordErr (y : OrdinaryVars k i → ℝ) (p : Positions k) :=
  if h : p.val.2.val < k.k (i+1) then (0 : ℝ) else y (.inr (.inr ⟨p,h⟩))

theorem pack_bounds {x : Fin m → ℝ} {t : ℝ} {η : Positions k → ℝ}
    (hx : ∀ j, |x j| ≤ 1) (ht : |t| ≤ contactScale N) (he : BandErrors k N s i η) :
    ∀ j, |packOrd k i x t η j| ≤ ordBound k N s i j := by
  rintro (j | (_ | p))
  · exact hx j
  · exact ht
  · exact errorBound_iff.mpr fun b hb => he.2 b hb p.val

theorem unpack_errors {x : Fin m → ℝ} {t : ℝ} {η : Positions k → ℝ}
    (he : BandErrors k N s i η) : ordErr (packOrd k i x t η) = η := by
  funext p
  unfold ordErr
  split
  · exact (he.1 _ ‹_›).symm
  · rfl

theorem unpack_bounds {y : OrdinaryVars k i → ℝ} (hy : ∀ j, |y j| ≤ ordBound k N s i j) :
    (∀ j, |ordX y j| ≤ 1) ∧ |ordT y| ≤ contactScale N ∧ BandErrors k N s i (ordErr y) := by
  refine ⟨fun j => hy (.inl j),hy (.inr (.inl ())),fun p hp => dif_pos hp,?_⟩
  intro b hb p hp
  unfold ordErr
  split
  · rw [abs_zero]
    exact (liftRadius_pos _ _ _ _).le
  · rename_i hl
    exact (errorBound_iff (p := p)).mp (hy (.inr (.inr ⟨p,hl⟩))) b hb hp

theorem ordErr_sum (y : OrdinaryVars k i → ℝ) (g : Positions k → ℝ) :
    (∑ p, g p * ordErr y p) = ∑ p : Later k i, g p.val * y (.inr (.inr p)) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Positions k => p.val.2.val < k.k (i+1))]
  rw [sum_eq_zero (s := univ) (f := fun p : {p : Positions k // p.val.2.val < k.k (i+1)} =>
    g p.val * ordErr y p.val) (fun p _ => by rw [ordErr,dif_pos p.property,mul_zero]), zero_add]
  exact sum_congr rfl fun p _ => by rw [ordErr,dif_neg p.property]

end SmoothedSDP.Lattice
