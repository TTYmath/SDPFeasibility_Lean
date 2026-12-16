import SmoothedSDP.ReverseScale

/-!
# The order and dimensions recorded for the vector case

Only the final n − r entries of the permutation are recorded. The values
a i are the prefix lengths after dropping the small pivots at level i + 1.
-/

namespace SmoothedSDP.Lattice

/-- Independent entries in the trailing principal block starting at r. -/
abbrev Trail (n r : ℕ) := {p : Fin n × Fin n // r ≤ p.1.val ∧ p.1 ≤ p.2}

structure XShape (n m : ℕ) where
  r : ℕ
  σ : Equiv.Perm (Fin n)
  a : ℕ → ℕ
  mono : Monotone a
  lo : ∀ i, r ≤ a i
  hi : ∀ i, a i ≤ n
  large : m ≤ Fintype.card (Trail n r)
  small : Fintype.card (Trail n r) ≤ 3 * m

end SmoothedSDP.Lattice
