import SmoothedSDP.UniformCode
import SmoothedSDP.WeakRational

/-! Bounds on the binary index words in the two face optimization problems. -/

namespace SmoothedSDP.Uniform
open Tape

class ShortKeys (I : Type) [Fintype I] [Code I] : Prop where
  bound : ∀ i : I, (word i).length ≤ 16 * (Fintype.card I + 1)

private theorem primal_length {n m : ℕ} (i : PrimalIndex n m) :
    (word i).length ≤ Fintype.card (PrimalIndex n m) + 3 := by
  rcases i with i | (_ | ⟨i,b⟩)
  · change (false :: Binary.unary i.val).length ≤ _
    simp [PrimalIndex, Binary.unary]
    omega
  · change [true,false].length ≤ _
    simp [PrimalIndex]
  · change (true :: true :: pair (Binary.unary i.val) [b]).length ≤ _
    simp [PrimalIndex, pair_length, Binary.unary]
    omega

private theorem dual_length {n m : ℕ} (i : DualIndex n m) :
    (word i).length ≤ Fintype.card (DualIndex n m) + 3 := by
  rcases i with i | ⟨(_ | i),b⟩
  · change (false :: Binary.unary i.val).length ≤ _
    simp [DualIndex, Binary.unary]
    omega
  · change (true :: pair [false] [b]).length ≤ _
    simp [DualIndex, pair_length]
    omega
  · change (true :: pair (true :: Binary.unary i.val) [b]).length ≤ _
    simp [DualIndex, pair_length, Binary.unary]
    omega

private theorem short_pair {I : Type} [Fintype I] [Code I]
    (h : ∀ i : I, (word i).length ≤ Fintype.card I + 3) : ShortKeys (I × I) where
  bound p := by
    change (pair (word p.1) (word p.2)).length ≤ _
    rw [pair_length, Fintype.card_prod]
    have hc := Nat.le_mul_of_pos_right (Fintype.card I) (Fintype.card_pos_iff.mpr ⟨p.1⟩)
    have h₁ := h p.1
    have h₂ := h p.2
    omega

instance (n m : ℕ) : ShortKeys (PrimalIndex n m) where
  bound i := by have := primal_length i; omega

instance (n m : ℕ) : ShortKeys (DualIndex n m) where
  bound i := by have := dual_length i; omega

instance (n m : ℕ) : ShortKeys (PrimalIndex n m × PrimalIndex n m) :=
  short_pair primal_length

instance (n m : ℕ) : ShortKeys (DualIndex n m × DualIndex n m) :=
  short_pair dual_length

end SmoothedSDP.Uniform
