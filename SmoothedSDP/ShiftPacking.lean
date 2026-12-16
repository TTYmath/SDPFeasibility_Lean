import SmoothedSDP.Sections
import SmoothedSDP.Primitive
import SmoothedSDP.MaxMinor
import SmoothedSDP.Residues

/-!
# Packing translated copies in an enlarged integer box

Let V contain all successful differences. Use Q with kernel L given
by covering and separation inside V. A large minor provides many distinct
integer images with small real lifts. Surjectivity supplies integral lifts.
Covering permits shortening them in their fibers. Separation shows that
a difference of two shortened lifts in V must have zero image.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset
variable {p j t : ℕ}

private theorem small_lift (L : Submodule ℝ (Fin p → ℝ))
    (hc : Covers L (p * (2 * ((t : ℝ) + 1)) / 2))
    (Q : Matrix (Fin j) (Fin p) ℤ) (hs : Function.Surjective Q.mulVec)
    (hk : ∀ x : Fin p → ℝ, Q.map (Int.cast : ℤ → ℝ) *ᵥ x = 0 ↔ x ∈ L)
    (b : Fin j → ℤ) (x : Fin p → ℝ)
    (he : Q.map (Int.cast : ℤ → ℝ) *ᵥ x = realVec b)
    (hx : ∀ i, |x i| ≤ (t : ℝ) + 1) :
    ∃ z : Fin p → ℤ, Q *ᵥ z = b ∧ ∀ i, |z i| ≤ (((p+1)*(t+1) : ℕ) : ℤ) := by
  obtain ⟨y, hy⟩ := hs b
  have hm : realVec y - x ∈ L := (hk _).mp (by
    rw [mulVec_sub, realVec_mul, hy, he, sub_self])
  obtain ⟨u, hu, h⟩ := hc _ hm
  refine ⟨y - u, ?_, fun i => ?_⟩
  · have hz := (hk _).mpr hu
    apply realVec_inj
    rw [← realVec_mul, realVec_sub, mulVec_sub, hz, sub_zero, realVec_mul, hy]
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, Pi.sub_apply, Int.cast_sub, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hi := h i
    simp only [Pi.sub_apply, realVec] at hi
    rw [show (y i : ℝ) - u i = ((y i : ℝ) - x i - u i) + x i by ring]
    exact (abs_add_le _ _).trans ((add_le_add hi (hx i)).trans_eq (by ring))

/-- The number of available shifts keeps the Gram determinant factor.
The inequality on the last line is the disjointness needed in the count. -/
theorem many_shifts (V L : Submodule ℝ (Fin p → ℝ))
    (hc : Covers L (p * (2 * ((t : ℝ) + 1)) / 2))
    (hsep : ∀ v : Fin p → ℤ, realVec v ∈ V → ∀ x ∈ L,
      (∀ i, |realVec v i - x i| ≤ 2 * ((t : ℝ) + 1)) → realVec v ∈ L)
    (Q : Matrix (Fin j) (Fin p) ℤ) (hs : Function.Surjective Q.mulVec)
    (hk : ∀ x : Fin p → ℝ, Q.map (Int.cast : ℤ → ℝ) *ᵥ x = 0 ↔ x ∈ L) :
    ∃ k : ℕ, ∃ s : Fin k → Fin p → ℤ,
      Real.sqrt (((Q * Qᵀ).det : ℤ) : ℝ) * (t : ℝ)^j ≤ (p : ℝ)^j * k ∧
      (∀ a i, |s a i| ≤ (((p+1)*(t+1) : ℕ) : ℤ)) ∧
      ∀ a b, realVec (s a - s b) ∈ V → a = b := by
  obtain ⟨e, hdet, hmax⟩ := max_minor Q hs
  let A := Q.submatrix id e
  let I := Fin A.det.natAbs × (Fin j → Fin t)
  let g := (Fintype.equivFin I).symm
  obtain ⟨f, hf, hbox⟩ := residues A hdet t
  have hreal (a : I) : ∃ x : Fin p → ℝ,
      Q.map (Int.cast : ℤ → ℝ) *ᵥ x = realVec (f a) ∧ ∀ i, |x i| ≤ (t : ℝ) + 1 := by
    obtain ⟨u, hu, hu'⟩ := hbox a
    exact ⟨scatter e u, by rw [mulVec_scatter, submatrix_map]; exact hu,
      scatter_bound e u (by positivity) hu'⟩
  choose x he hx using hreal
  choose s hs' hsmall using fun a => small_lift L hc Q hs hk (f a) (x a) (he a) (hx a)
  refine ⟨Fintype.card I, s ∘ g, ?_, fun a => hsmall (g a), ?_⟩
  · simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmax (by positivity)
  · suffices h : ∀ a b, realVec (s a - s b) ∈ V → a = b from
      fun a b hv => g.injective (h _ _ hv)
    intro a b hv
    have hl : realVec (s a - s b) - (x a - x b) ∈ L := (hk _).mp (by
      rw [mulVec_sub, realVec_mul, mulVec_sub, hs', hs', realVec_sub, mulVec_sub, he, he,
        sub_self])
    have hz := hsep _ hv _ hl (by
      intro i
      rw [Pi.sub_apply, sub_sub_cancel, Pi.sub_apply]
      exact (abs_sub _ _).trans ((add_le_add (hx a i) (hx b i)).trans_eq (by ring)))
    have hzero := (hk _).mpr hz
    rw [realVec_mul, mulVec_sub, hs', hs', ← realVec_zero] at hzero
    exact hf (sub_eq_zero.mp (realVec_inj hzero))

/-- Inject the successful row and the shift label together into the
larger box. This counts the whole event without partitioning into cells. -/
theorem packing_card {H k B : ℕ} (P : (Fin p → Fin H) → Prop)
    (s : Fin k → Fin p → ℤ) (hb : ∀ a i, |s a i| ≤ (B : ℤ))
    (hinj : ∀ (x y : Fin p → Fin H), P x → P y → ∀ a b,
      (∀ i, ((x i).val : ℤ) + s a i = (y i).val + s b i) → a = b) :
    Nat.card {x // P x} * k ≤ (H + 2 * B) ^ p := by
  classical
  let f (u : {x // P x} × Fin k) (i : Fin p) : Fin (H + 2 * B) :=
    ⟨(((u.1.val i).val : ℤ) + s u.2 i + B).toNat, by
      have := (u.1.val i).isLt
      have := abs_le.mp (hb u.2 i)
      omega⟩
  have hi : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ h
    have hxy (i) : ((x i).val : ℤ) + s a i = (y i).val + s b i := by
      have := congrArg Fin.val (congrFun h i)
      dsimp [f] at this
      have ha := abs_le.mp (hb a i)
      have hb' := abs_le.mp (hb b i)
      omega
    obtain rfl := hinj x y hx hy a b hxy
    have h : x = y := funext fun i => Fin.ext (by have := hxy i; omega)
    subst y
    rfl
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] using Fintype.card_le_of_injective f hi

end SmoothedSDP.Lattice
