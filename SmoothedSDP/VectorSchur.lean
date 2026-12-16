import SmoothedSDP.VectorHit
import SmoothedSDP.VectorSplit

/-!
# The realized Schur complement on a conditioned block

All leading rows are unchanged when the selected positions are filled.
At a selected position, the modified affine entry differs by exactly
the digit increment paired with the projected coefficient vector.
-/

noncomputable section
namespace SmoothedSDP.Lattice.VTest
open Finset Matrix MvPolynomial

variable {n m e H N s : ℕ} (k : XShape n m)

theorem loc_eq (a : Fin k.H) :
    k.loc a = Fintype.equivFin _ s(fst k a, snd k a) := rfl

theorem outside (l : Fin k.r) (b : Fin n) :
    Fintype.equivFin _ s(lead k l, b) ∉ Set.range k.loc := by
  rintro ⟨a,ha⟩
  rw [loc_eq] at ha
  have he := (Fintype.equivFin _).injective ha
  let j := Fin.castLE ((k.lo 0).trans (k.hi 0)) l
  have h₁ : j.val < k.r := l.isLt
  have h₂ := (pos k a).property.1
  have h₃ : (pos k a).val.1.val ≤ (pos k a).val.2.val := (pos k a).property.2
  rcases Sym2.eq_iff.mp he with ⟨hx,_⟩ | ⟨_,hx⟩
  · have h : (pos k a).val.1 = j := k.σ.injective hx
    omega
  · have h : (pos k a).val.2 = j := k.σ.injective hx
    omega

private theorem first_eq (V : FirstDraw n m H) (j : Fin m) (a b : Fin n) :
    firstRows V j a b = ((firstReindex n m H V j (Fintype.equivFin _ s(a,b))).val : ℝ) -
      ⌈Real.sqrt H⌉₊ := by
  simp only [firstRows, Grid.gridRows, Grid.fromEntries, Matrix.of_apply, Int.cast_sub,
    Int.cast_natCast, firstReindex_apply, Equiv.symm_apply_apply]

variable (N s : ℕ) (Q : Matrix (Fin e) (Fin m) ℤ)
  (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ)
  (V : FirstDraw n m H)

def fixed : Model k e where
  Q := Q
  G := starPoly N s (fun j => A j + firstRows V j) A₀ Q
  deg := starPoly_degree N s _ _ Q
  c a j := ((firstReindex n m H V j (k.loc a)).val : ℝ)

def starAt (θ : Fin (e + 1) → ℝ) :=
  xStar N s (fun j => A j + firstRows V j) A₀ (vectorX Q θ) (θ 0)

theorem fixed_eval (θ : Fin (e + 1) → ℝ) :
    (fixed k N s Q A A₀ V).G.map (eval θ) = starAt N s Q A A₀ V θ := by
  ext i j
  exact eval_starPoly N s _ _ _ θ i j

variable (Z : BlockDraw (Fin k.H) m H) (θ : Fin (e + 1) → ℝ)

theorem lead_eq (l : Fin k.r) (b : Fin n) :
    starAt N s Q A A₀ (blockFill k.loc V Z) θ (lead k l) b =
    starAt N s Q A A₀ V θ (lead k l) b := by
  have h (j : Fin m) : firstRows (blockFill k.loc V Z) j (lead k l) b =
      firstRows V j (lead k l) b := by
    rw [first_eq, first_eq, blockFill_outside _ _ _ _ (outside k l b)]
  simp only [starAt, xStar, Sign.pencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, h]

theorem submatrix_eq :
    (starAt N s Q A A₀ (blockFill k.loc V Z) θ).submatrix (lead k) (lead k) =
    (starAt N s Q A A₀ V θ).submatrix (lead k) (lead k) := by
  ext a b
  exact lead_eq k N s Q A A₀ V Z θ a _

theorem pivot_eq (a b : Fin n) :
    pivotEntry (starAt N s Q A A₀ (blockFill k.loc V Z) θ) (lead k) a b =
    pivotEntry (starAt N s Q A A₀ V θ) (lead k) a b := by
  have h (i : Fin n) :
      crossColumn (starAt N s Q A A₀ (blockFill k.loc V Z) θ) (lead k) i =
      crossColumn (starAt N s Q A A₀ V θ) (lead k) i :=
    funext fun l => lead_eq k N s Q A A₀ V Z θ l i
  rw [pivotEntry, pivotEntry, h a, h b, submatrix_eq]

theorem entry_eq (a : Fin k.H) :
    starAt N s Q A A₀ (blockFill k.loc V Z) θ (fst k a) (snd k a) =
    starAt N s Q A A₀ V θ (fst k a) (snd k a) +
      (∑ j, ((Z a j).val : ℝ) * vectorX Q θ j) -
      (∑ j, (fixed k N s Q A A₀ V).c a j * vectorX Q θ j) := by
  have h (j : Fin m) : firstRows (blockFill k.loc V Z) j (fst k a) (snd k a) =
      firstRows V j (fst k a) (snd k a) + ((Z a j).val : ℝ) -
        (fixed k N s Q A A₀ V).c a j := by
    rw [first_eq, first_eq, ← loc_eq, blockFill_loc]
    unfold fixed
    dsimp only
    ring
  simp only [starAt, xStar, Sign.pencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, h, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]
  simp only [mul_comm (vectorX Q θ _)]
  ring

theorem residual_eq (y : Kept k (levels m) → ℝ) (a : Fin k.H) :
    (∑ j, ((Z a j).val : ℝ) * vectorX Q θ j) - (fixed k N s Q A A₀ V).offset θ y a =
    pivotResidual (starAt N s Q A A₀ (blockFill k.loc V Z) θ) (lead k) (fst k a) (snd k a) -
      gram y (pos k a).val.1 (pos k a).val.2 := by
  simp only [Model.offset, fixed_eval, pivotResidual_apply, pivot_eq, entry_eq]
  change _ - ((∑ j, _ * vectorX Q θ j) - _ + _ + _) = _
  ring

end SmoothedSDP.Lattice.VTest
