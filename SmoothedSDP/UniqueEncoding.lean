import SmoothedSDP.DenseCode

/-!
# Unique decoding of a complete rational instance

The two dimensions are part of the code. The following result also
identifies the unconsumed suffix, with no assumption on its length.
-/
namespace SmoothedSDP.Binary

theorem encode_unique_all {n m n' m' : ℕ}
    {A₀ : Matrix (Fin n) (Fin n) ℚ} {B₀ : Matrix (Fin n') (Fin n') ℚ}
    {b : Fin m → ℚ} {c : Fin m' → ℚ} {X : RatTuple n m} {Y : RatTuple n' m'}
    {s t : List Bool} (h : encode A₀ b X ++ s = encode B₀ c Y ++ t) :
    n = n' ∧ m = m' ∧ HEq A₀ B₀ ∧ HEq b c ∧ HEq X Y ∧ s = t := by
  have hp := h
  simp only [encode, List.append_assoc] at hp
  obtain ⟨rfl,hm⟩ := natural_unique hp
  obtain ⟨rfl,h₀⟩ := natural_unique hm
  obtain ⟨rfl,hb⟩ := mat_unique h₀
  obtain ⟨hv,_⟩ := vector_unique hb (fun _ {_ _} hi =>
    ⟨congrArg rational (rational_unique hi).1, (rational_unique hi).2⟩)
  have he : b = c := funext fun i =>
    (rational_unique (congrArg (· ++ []) (congrFun hv i))).1
  subst c
  obtain ⟨rfl,ht⟩ := encode_unique h
  exact ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,ht⟩

/-- Packaging the dimensions with the data gives ordinary equality of
decoded instances. -/
structure DenseInput where
  n : ℕ
  m : ℕ
  A₀ : Matrix (Fin n) (Fin n) ℚ
  b : Fin m → ℚ
  X : RatTuple n m

def DenseInput.code (a : DenseInput) := encode a.A₀ a.b a.X

theorem DenseInput.code_unique {a b : DenseInput} {s t : List Bool} :
    a.code ++ s = b.code ++ t ↔ a = b ∧ s = t := by
  constructor
  · cases a
    cases b
    intro h
    obtain ⟨rfl,rfl,h₀,hb,hX,ht⟩ := encode_unique_all h
    cases eq_of_heq h₀
    cases eq_of_heq hb
    cases eq_of_heq hX
    exact ⟨rfl,ht⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end SmoothedSDP.Binary
