import SmoothedSDP.Encoded

/-! The two parameter dependent pencils used by the exact tests. -/
noncomputable section
namespace SmoothedSDP.Exact
open Matrix
variable {n m : ℕ}

def border {R : Type} [Zero R] (z : R) (H : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  of (Fin.cons (Fin.cons z (fun _ => 0)) (fun i => Fin.cons 0 (H i)))

def base {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (dual : Bool) (t : R) :=
  border 0 (if dual then t • A else 0)

def rows {R : Type} [CommRing R] (b : Fin m → R)
    (X : Fin m → Matrix (Fin n) (Fin n) R) (dual : Bool) (t : R) (i : Fin m) :=
  if dual then border 0 (X i) else border (-b i) (X i - (t*b i) • (1 : Matrix (Fin n) (Fin n) R))

def boxVal (B : Matrix (Fin n) (Fin n) ℝ) (Y : InputTuple n m) : ℝ :=
  sSup {u : ℝ | ∃ x : Fin m → ℝ, ‖x‖ ≤ 1 ∧
    (B + Sign.pencil Y x - u • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef}

def val (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (X : InputTuple n m) (dual : Bool) (t : ℝ) : ℝ :=
  boxVal (base A dual t) (rows b X dual t)

def good (dual : Bool) (z : ℝ) : Prop := if dual then 0 ≤ z else z ≤ 0

def testSize (n m M c : ℕ) := (n^m * M)^c

def tiny (k : ℕ) : ℚ := ((2 : ℚ)^k)⁻¹

end SmoothedSDP.Exact
