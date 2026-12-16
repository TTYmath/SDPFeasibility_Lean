import SmoothedSDP.ExactSystems
import SmoothedSDP.RealizedPrecision

/-!
# Applying the Porkolab–Khachiyan decision bound

Use the result for 2r rational inequalities. We allow a common exponent
for the arithmetic operation count, the bit length and the polynomial
cost per operation. The solver has no access to the sampling grid.
-/
namespace SmoothedSDP.PK
open Matrix Finset Sign

abbrev System (n r : ℕ) := Fin r × Bool → Matrix (Fin n) (Fin n) ℚ × ℚ

variable {n m r h τ M : ℕ}

def Sized (F : System n r) (τ : ℕ) : Prop :=
  ∀ s, ((F s).1.map (Rat.cast : ℚ → ℝ)).IsHermitian ∧
    ratBinarySize (F s).2 ≤ τ ∧ ∀ i j, ratBinarySize ((F s).1 i j) ≤ τ

/-- The published arithmetic and intermediate-size estimates, with
polynomial bit work per elementary operation. -/
structure Solver (h : ℕ) where
  answer : ∀ {n r}, System n r → Bool
  operations : ∀ {n r}, System n r → ℕ
  bits : ∀ {n r}, System n r → ℕ
  cost : ∀ {n r}, System n r → ℕ
  correct : ∀ {n r} (F : System n r), (∀ i, ((F i).1.map (Rat.cast : ℚ → ℝ)).IsHermitian) →
    (answer F = true ↔ linearPSD F)
  bounds : ∀ {n r τ} (F : System n r), 2 ≤ n → 1 ≤ r → 1 ≤ τ → Sized F τ →
    operations F ≤ 2 * r * n ^ (h * min (2 * r) (n ^ 2)) ∧
    bits F ≤ τ * n ^ (h * min (2 * r) (n ^ 2))
  bitCost : ∀ {n r} (F : System n r), cost F ≤ operations F * (1 + bits F) ^ h

def exponent (h : ℕ) := 2 * (h + h * h)

theorem bound (p : Solver h) (F : System n r) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hM : 1 ≤ M) (hrM : r ≤ M) (hf : Sized F M) :
    p.cost F ≤ (2 * n) ^ (exponent h * r) * (2 * M) ^ (h + 1) := by
  obtain ⟨ho,hb⟩ := p.bounds F hn hr hM hf
  let k := h * min (2 * r) (n ^ 2)
  have he : k + k * h ≤ exponent h * r := by
    have hq : k ≤ h * (2 * r) := Nat.mul_le_mul_left _ (min_le_left _ _)
    exact (Nat.add_le_add hq (Nat.mul_le_mul_right h hq)).trans
      (by unfold exponent; ring_nf; exact le_rfl)
  have hb' : 1 + p.bits F ≤ (2 * M) * n ^ k := by
    have hx : 1 ≤ M * n ^ k := Nat.mul_pos hM (by positivity)
    change p.bits F ≤ M * n ^ k at hb
    rw [mul_assoc]
    omega
  refine (p.bitCost _).trans ?_
  calc
    _ ≤ (2 * M * n ^ k) * ((2 * M) * n ^ k) ^ h :=
      Nat.mul_le_mul (ho.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrM)))
        (Nat.pow_le_pow_left hb' _)
    _ = n ^ (k + k * h) * (2 * M) ^ (h + 1) := by
      rw [mul_pow, ← pow_mul, pow_add, pow_succ]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) he).trans
      (Nat.pow_le_pow_left (by omega) _))

private theorem single {a : ℕ} (f : Fin a → ℕ) (i : Fin a) : f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

theorem primal_sized (hX : ∀ i, (realTuple X i).IsHermitian) :
    Sized (primalSystem b X) (denseSize A₀ b X) := by
  have hb (i) : ratBinarySize (b i) ≤ denseSize A₀ b X := by
    have := single (fun a => ratBinarySize (b a)) i
    unfold denseSize
    omega
  have hx (i j k) : ratBinarySize (X i j k) ≤ denseSize A₀ b X := by
    refine (single (fun a => ratBinarySize (X i j a)) k).trans ?_
    refine (single (fun a => ∑ c, ratBinarySize (X i a c)) j).trans ?_
    refine (single (fun a => ∑ c, ∑ d, ratBinarySize (X a c d)) i).trans ?_
    unfold denseSize coefficientSize
    omega
  rintro ⟨i,t⟩
  cases t with
  | true => exact ⟨hX i,hb i,hx i⟩
  | false =>
    have hneg : (-X i).map (Rat.cast : ℚ → ℝ) = -(realTuple X i) := by
      ext a c
      simp [realTuple]
    simp only [primalSystem,Bool.false_eq_true,if_false,hneg,ratBinarySize_neg,Matrix.neg_apply]
    exact ⟨(hX i).neg,hb i,hx i⟩

theorem primal_exact (p : Solver h) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hX : ∀ i, (realTuple X i).IsHermitian) :
    (p.answer (primalSystem b X) = true ↔ linearPSD (primalSystem b X)) ∧
    p.cost (primalSystem b X) ≤
      (2 * n) ^ (exponent h * m) * (2 * denseSize A₀ b X) ^ (h + 1) := by
  obtain ⟨hM,_,hmM⟩ := dense_dims A₀ b X (by omega) hm
  have hf := primal_sized A₀ b X hX
  exact ⟨p.correct _ (fun i => (hf i).1),bound p _ hn hm (by omega) hmM hf⟩

end SmoothedSDP.PK
