import SmoothedSDP.Grid
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Covering and separation by a rational subspace

Use the coordinate sup norm. Adding an integer vector within T of an
old span raises the covering radius by at most T/2. Maximize the rank
of the resulting subspace inside any fixed real subspace V.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Module Submodule
variable {p : ℕ}

def realVec (z : Fin p → ℤ) : Fin p → ℝ := fun i => z i

@[simp] theorem realVec_sub (x y : Fin p → ℤ) : realVec (x - y) = realVec x - realVec y := by
  ext i
  simp [realVec]

/-- Integer points in L approximate all points of L coordinatewise. -/
def Covers (L : Submodule ℝ (Fin p → ℝ)) (r : ℝ) : Prop :=
  ∀ x ∈ L, ∃ z : Fin p → ℤ, realVec z ∈ L ∧ ∀ i, |x i - z i| ≤ r

def RationalSpan (L : Submodule ℝ (Fin p → ℝ)) : Prop :=
  ∃ s : Set (Fin p → ℤ), L = span ℝ (realVec '' s)

private theorem cover_step {L : Submodule ℝ (Fin p → ℝ)} {r T : ℝ} {v : Fin p → ℤ}
    (hc : Covers L r) (x : Fin p → ℝ) (hx : x ∈ L) (hd : ∀ i, |realVec v i - x i| ≤ T) :
    Covers (L ⊔ ℝ ∙ realVec v) (r + T / 2) := by
  rintro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hy
  obtain ⟨u, rfl⟩ := mem_span_singleton.mp hb
  let m : ℤ := ⌊u + 1 / 2⌋
  have hm : |u - m| ≤ (1:ℝ) / 2 := abs_le.mpr
    ⟨by unfold m; linarith [Int.floor_le (u + 1 / 2)],
     by unfold m; linarith [Int.lt_floor_add_one (u + 1 / 2)]⟩
  obtain ⟨z, hz, h⟩ := hc (a + (u - m) • x) (L.add_mem ha (L.smul_mem _ hx))
  refine ⟨fun i => z i + m * v i, ?_, fun i => ?_⟩
  · have he : realVec (fun i => z i + m * v i) = realVec z + (m:ℝ) • realVec v := by
      ext i
      simp [realVec]
    rw [he]
    exact mem_sup.mpr ⟨_, hz, _, mem_span_singleton.mpr ⟨_, rfl⟩, rfl⟩
  · simp only [Int.cast_add, Int.cast_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realVec]
    have hi := h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have he : a i + u * (v i : ℝ) - (z i + (m : ℝ) * v i) =
        a i + (u - m) * x i - z i + (u - m) * ((v i : ℝ) - x i) := by ring
    rw [he]
    apply (abs_add_le _ _).trans (add_le_add hi ?_)
    rw [abs_mul, div_eq_mul_one_div, mul_comm T]
    exact mul_le_mul hm (hd i) (abs_nonneg _) (by norm_num)

/-- The separation holds for every integer point of V, including all
differences in a prescribed finite subset. -/
theorem cover_separate (V : Submodule ℝ (Fin p → ℝ)) {T : ℝ} (ht : 0 ≤ T) :
    ∃ L : Submodule ℝ (Fin p → ℝ), L ≤ V ∧ RationalSpan L ∧ Covers L (p * T / 2) ∧
      ∀ v : Fin p → ℤ, realVec v ∈ V → ∀ x ∈ L,
        (∀ i, |realVec v i - x i| ≤ T) → realVec v ∈ L := by
  classical
  let P (k : ℕ) := ∃ L : Submodule ℝ (Fin p → ℝ), finrank ℝ L = k ∧ L ≤ V ∧
    RationalSpan L ∧ Covers L (k * T / 2)
  have h₀ : P 0 := by
    refine ⟨⊥, by simp, bot_le, ⟨∅, by simp⟩, ?_⟩
    intro x hx
    have hx' : x = 0 := by simpa using hx
    subst x
    have he : realVec (0 : Fin p → ℤ) = 0 := by ext; simp [realVec]
    exact ⟨0, by rw [he]; exact zero_mem _, by simp⟩
  obtain ⟨L, he, hl, hs, hc⟩ := Nat.findGreatest_spec (Nat.zero_le p) h₀
  have hle (U : Submodule ℝ (Fin p → ℝ)) : finrank ℝ U ≤ p := by
    simpa only [finrank_pi, Fintype.card_fin] using U.finrank_le
  rw [← he] at hc
  refine ⟨L, hl, hs, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, h⟩ := hc x hx
    exact ⟨u, hu, fun i => (h i).trans (by gcongr; exact hle _)⟩
  intro v hv x hx hd
  by_contra hnot
  let U := L ⊔ ℝ ∙ realVec v
  have hlt : L < U := lt_of_le_not_ge le_sup_left fun h =>
    hnot (h ((show ℝ ∙ realVec v ≤ U from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))))
  have hk := Submodule.finrank_lt_finrank_of_lt hlt
  have hp : P (finrank ℝ U) := by
    refine ⟨U, rfl, sup_le hl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)), ?_, ?_⟩
    · obtain ⟨s, h⟩ := hs
      refine ⟨insert v s, ?_⟩
      unfold U
      rw [Set.image_insert_eq, span_insert, h, sup_comm]
    · intro y hy
      obtain ⟨z, hz, h⟩ := cover_step hc x hx hd y hy
      refine ⟨z, hz, fun i => (h i).trans ?_⟩
      have hk' : (finrank ℝ L : ℝ) + 1 ≤ finrank ℝ U := by exact_mod_cast hk
      linarith [mul_le_mul_of_nonneg_right hk' ht]
  exact hk.not_ge ((Nat.le_findGreatest (hle U) hp).trans_eq he.symm)

end SmoothedSDP.Lattice
