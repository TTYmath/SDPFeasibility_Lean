import CodeModel
import SmoothedSDP.UniqueEncoding

/-!
# Comparison of the two binary input formats

First compare numerical digits and traversal order independently.
Then identify the full word, its length and its unique parsing.
-/

namespace Fidelity
open SmoothedSDP

private theorem bits_eq (k a : ℕ) :
    (List.ofFn fun i : Fin k => a.testBit i.val) = Binary.digits k a := by
  induction k generalizing a with
  | zero => rw [List.ofFn_zero, Binary.digits]
  | succ k ih =>
    rw [List.ofFn_succ, Binary.digits]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_zero, Nat.testBit_succ, ih]

private theorem natWord_eq (a : ℕ) : natWord a = Binary.natural a := by
  simp only [natWord, bits_eq]
  rw [Nat.size_eq_bits_len]
  rfl

private theorem ratWord_eq (q : ℚ) : ratWord q = Binary.rational q := by
  rw [ratWord, natWord_eq, natWord_eq]
  rfl

private theorem flatten_eq {k : ℕ} (f : Fin k → List Bool) :
    (List.ofFn f).flatten = Binary.vector f := by
  induction k with
  | zero => rw [List.ofFn_zero, List.flatten_nil, Binary.vector]
  | succ k ih => rw [List.ofFn_succ, List.flatten_cons, Binary.vector, ih]

variable {n m : ℕ}

private theorem matrixWord_eq (B : Matrix (Fin n) (Fin n) ℚ) :
    matrixWord B = Binary.mat B := by
  simp only [matrixWord, ratWord_eq, flatten_eq, Binary.mat]

theorem code_eq (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) :
    code A₀ b A = SmoothedSDP.Binary.encode A₀ b A := by
  simp only [code, natWord_eq, matrixWord_eq, ratWord_eq, flatten_eq, Binary.encode]

theorem code_length (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) :
    (code A₀ b A).length = denseSize A₀ b A := by
  rw [code_eq, Binary.encode_length]

/-- Codes can be parsed uniquely even across different dimensions and
with arbitrary trailing bits. -/
theorem code_unique {n' m' : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℚ}
    {B₀ : Matrix (Fin n') (Fin n') ℚ} {b : Fin m → ℚ} {c : Fin m' → ℚ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℚ} {B : Fin m' → Matrix (Fin n') (Fin n') ℚ}
    {s t : List Bool} (h : code A₀ b A ++ s = code B₀ c B ++ t) :
    n = n' ∧ m = m' ∧ HEq A₀ B₀ ∧ HEq b c ∧ HEq A B ∧ s = t := by
  rw [code_eq, code_eq] at h
  exact Binary.encode_unique_all h

end Fidelity
