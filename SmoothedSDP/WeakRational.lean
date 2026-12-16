import SmoothedSDP.FaceEstimate
import SmoothedSDP.FaceLowerGrid

/-!
# Rational equality descriptions of the face SDPs

The diagonal lower slacks recover every free parameter up to a constant.
Use these entries as coordinates to describe the matrix image by linear
equalities. The upper slack for w is the objective to minimize.
-/

namespace SmoothedSDP
open Matrix Finset

namespace Weak

structure Slice (I J : Type) where
  center : Matrix J J ℚ
  lhs : I → Matrix J J ℚ
  rhs : I → ℚ
  objective : Matrix J J ℚ
  inner : ℚ
  outer : ℚ

variable {ι J : Type} [DecidableEq ι] [DecidableEq J]

def unit (a b : J) : Matrix J J ℚ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

def symmetricUnit (a b : J) : Matrix J J ℚ :=
  (1 / 2 : ℚ) • (unit a b + unit b a)

def directions (F : (ι → ℚ) → Matrix J J ℚ) (i : ι) := F (Pi.single i 1) - F 0

variable [Fintype ι] (F : (ι → ℚ) → Matrix J J ℚ) (lower : ι → J)

def equation (ij : J × J) : Matrix J J ℚ :=
  symmetricUnit ij.1 ij.2 -
    ∑ i, directions F i ij.1 ij.2 • unit (lower i) (lower i)

def constant (ij : J × J) : ℚ :=
  F 0 ij.1 ij.2 - ∑ i, F 0 (lower i) (lower i) * directions F i ij.1 ij.2

def makeSlice (c : ι → ℚ) (o : J) (D : ℚ) : Slice (J × J) J where
  center := F c
  lhs := equation F lower
  rhs := constant F lower
  objective := unit o o
  inner := 1 / 4
  outer := 5 * D ^ 3

end Weak

abbrev PrimalIndex (n m : ℕ) := Fin n ⊕ Option (Fin m × Bool)
abbrev DualIndex (n m : ℕ) := Fin n ⊕ (Option (Fin m) × Bool)

variable {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

def primalCenterRat (f : PrimalFace m) (i : Fin m) : ℚ :=
  if i = f.1 then -3 * faceD A₀ b X / 2 else 0

def dualCenterRat (f : DualFace m) (i : Option (Fin m)) : ℚ :=
  if i = dualSlot f then -3 * faceD A₀ b X / 2 else i.elim (1 / 2) (fun _ => 0)

def primalSlackRat (f : PrimalFace m) (u : Fin m → ℚ) :
    Matrix (PrimalIndex n m) (PrimalIndex n m) ℚ :=
  let x : Fin m → ℚ := fun i => if i = f.1 then (if f.2 then 1 else -1) else u i
  let R (i : Fin m) := if i = f.1 then 2 * faceD A₀ b X else 1
  let s (r : Option (Fin m × Bool)) :=
    r.elim (-(x ⬝ᵥ b) - u f.1) fun k => if k.2 then R k.1 - u k.1 else u k.1 - (-(R k.1))
  fromBlocks ((∑ i, x i • X i) - u f.1 • 1) 0 0 (diagonal s)

def dualSlackRat (f : DualFace m) (u : Option (Fin m) → ℚ) :
    Matrix (DualIndex n m) (DualIndex n m) ℚ :=
  let z : ℚ × (Fin m → ℚ) := match f with
    | none => (1, fun i => u (some i))
    | some a => (u none, fun i => if i = a.1 then (if a.2 then 1 else -1) else u (some i))
  let I (i : Option (Fin m)) : ℚ × ℚ :=
    if i = dualSlot f then (-(2 * faceD A₀ b X), 2 * faceD A₀ b X)
    else i.elim (0, 1) (fun _ => (-1, 1))
  let s (r : Option (Fin m) × Bool) :=
    if r.2 then (I r.1).2 - u r.1 else u r.1 - (I r.1).1
  fromBlocks (z.1 • A₀ + (∑ i, z.2 i • X i) - u (dualSlot f) • 1) 0 0 (diagonal s)

def primalSlice (f : PrimalFace m) :
    Weak.Slice (PrimalIndex n m × PrimalIndex n m) (PrimalIndex n m) :=
  Weak.makeSlice (primalSlackRat A₀ b X f) (fun i => Sum.inr (some (i, false)))
    (primalCenterRat A₀ b X f) (Sum.inr (some (f.1, true))) (faceD A₀ b X)

def dualSlice (f : DualFace m) :
    Weak.Slice (DualIndex n m × DualIndex n m) (DualIndex n m) :=
  Weak.makeSlice (dualSlackRat A₀ b X f) (fun i => Sum.inr (i, false))
    (dualCenterRat A₀ b X f) (Sum.inr (dualSlot f, true)) (faceD A₀ b X)

end SmoothedSDP
