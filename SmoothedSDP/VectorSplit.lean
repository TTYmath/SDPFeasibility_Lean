import SmoothedSDP.GridProduct
import SmoothedSDP.CoreOperator
import SmoothedSDP.Main

/-!
# The independent draws for a fixed vector subspace

The first draw is indexed by a row and an unordered pair. Each second
draw is a vector in the ordinary upper-triangular coordinates. On the
event representing a sample, the realized pencil agrees with the first
draw pencil at every point of the chosen subspace.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Sign

variable {n m r e H ℓ : ℕ} {ι : Type}

/-- An independent ordinary upper triangle per kernel column. -/
abbrev VectorDraw (n r H : ℕ) := Fin r → Fin (triangleDim n) → Fin (secondWidth H)

def vectorRows (P : VectorDraw n r H) (j : Fin r) : Matrix (Fin n) (Fin n) ℝ :=
  ordinary (fun k => ((P j k).val : ℝ))

theorem vectorRows_apply (P : VectorDraw n r H) (j : Fin r) (u v : Fin n) :
    vectorRows P j u v = ((P j (Fintype.equivFin _ s(u,v))).val : ℝ) := rfl

/-- Reindex the uniform matrix noise without changing its law. -/
def vectorReindex (n r H : ℕ) :
    Grid.Sample n r (secondWidth H) ≃ VectorDraw n r H where
  toFun P j k := P j ((Fintype.equivFin _).symm k)
  invFun Z j c := Z j (Fintype.equivFin _ c)
  left_inv P := by funext j c; simp
  right_inv Z := by funext j k; simp

theorem vectorRows_reindex (P : Grid.Sample n r (secondWidth H)) :
    vectorRows (vectorReindex n r H P) = fun j => Grid.noise (P j) := by
  funext j
  ext u v
  simp [vectorRows_apply, vectorReindex, Grid.noise]

/-- The m entries at each of the selected positions of the first draw. -/
abbrev BlockDraw (ι : Type) (m H : ℕ) := ι → Fin m → Fin (H + 2 * ⌈Real.sqrt H⌉₊)

/-- Replace the chosen positions and leave every other entry fixed. -/
def blockFill (loc : ι ↪ Fin (triangleDim n)) (V₀ : FirstDraw n m H)
    (Z : BlockDraw ι m H) : FirstDraw n m H :=
  fun p => Function.extend loc Z (fun k i => firstReindex n m H V₀ i k)
    (Fintype.equivFin _ p.2) p.1

theorem blockFill_loc (loc : ι ↪ Fin (triangleDim n)) (V₀ : FirstDraw n m H)
    (Z : BlockDraw ι m H) (a : ι) (i : Fin m) :
    firstReindex n m H (blockFill loc V₀ Z) i (loc a) = Z a i := by
  simp only [firstReindex_apply, blockFill, Equiv.apply_symm_apply, loc.injective.extend_apply]

theorem blockFill_outside (loc : ι ↪ Fin (triangleDim n)) (V₀ : FirstDraw n m H)
    (Z : BlockDraw ι m H) (j : Fin (triangleDim n)) (hj : j ∉ Set.range loc) (i : Fin m) :
    firstReindex n m H (blockFill loc V₀ Z) i j = firstReindex n m H V₀ i j := by
  simp only [firstReindex_apply, blockFill, Equiv.apply_symm_apply,
    Function.extend_apply' _ _ _ hj]

/-- The event on the full pair of independent draws for one record. -/
def vectorDrawEvent (S : Finset (Grid.Sample n m H)) (f : ↥S → Prop)
    (B : Matrix (Fin m) (Fin r) ℤ) (V : FirstDraw n m H) (P : VectorDraw n r H) : Prop :=
  ∃ U : ↥S, f U ∧ ∀ i, Grid.noise (U.val i) =
    Grid.shiftRows (firstRows V) (toReal B) (vectorRows P) i

/-- The first event contains no random second draw. Its quantifier
permits that draw and the original sample to vary with the block. -/
def vectorFirstEvent (S : Finset (Grid.Sample n m H)) (f : ↥S → Prop)
    (B : Matrix (Fin m) (Fin r) ℤ) (loc : ι ↪ Fin (triangleDim n))
    (V₀ : FirstDraw n m H) (Z : BlockDraw ι m H) : Prop :=
  ∃ P, vectorDrawEvent S f B (blockFill loc V₀ Z) P

theorem vectorDrawEvent.realized {S : Finset (Perturbation n m ℓ)} {f : ↥S → Prop}
    {B : Matrix (Fin m) (Fin r) ℤ} {V : FirstDraw n m (2 ^ ℓ)}
    {P : VectorDraw n r (2 ^ ℓ)} (h : vectorDrawEvent S f B V P)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ∃ U : ↥S, f U ∧ perturbed A U.val =
      Grid.shiftRows (fun i => A i + firstRows V i) (toReal B) (vectorRows P) := by
  obtain ⟨U, hu, he⟩ := h
  refine ⟨U, hu, ?_⟩
  funext i
  rw [perturbed, he, Grid.shiftRows, Grid.shiftRows, add_assoc]

/-- The same realization works simultaneously for every projected vector. -/
theorem vectorDrawEvent.pencil {S : Finset (Perturbation n m ℓ)} {f : ↥S → Prop}
    {Q : Matrix (Fin e) (Fin m) ℤ} {B : Matrix (Fin m) (Fin (m - e)) ℤ}
    {V : FirstDraw n m (2 ^ ℓ)} {P : VectorDraw n (m - e) (2 ^ ℓ)} {W : ℝ}
    (h : vectorDrawEvent S f B V P) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hB : KernelBasis W Q B) :
    ∃ U : ↥S, f U ∧ perturbed A U.val =
      Grid.shiftRows (fun i => A i + firstRows V i) (toReal B) (vectorRows P) ∧
      ∀ x ∈ realRowSpace Q, Sign.pencil (perturbed A U.val) x =
        Sign.pencil (fun i => A i + firstRows V i) x := by
  obtain ⟨U, hu, he⟩ := h.realized A
  refine ⟨U, hu, he, fun x hx => ?_⟩
  rw [he, hB.pencil hx]

end SmoothedSDP.Lattice
