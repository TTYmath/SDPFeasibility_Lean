import SmoothedSDP.LabelModel

/-!
# Cumulative numbers of retained pivot columns

Index zero means no columns. After the last level the sequence is
extended constantly so that the shape is determined by L integers.
-/
namespace SmoothedSDP.Lattice

structure BandShape (n m : ℕ) where
  k : ℕ → ℕ
  zero : k 0 = 0
  mono : Monotone k
  bounded : ∀ i, k i ≤ n
  nonempty : 1 ≤ k (levels m)
  stop : ∀ i, levels m ≤ i → k i = k (levels m)

end SmoothedSDP.Lattice
