import SmoothedSDP.Critical
import SmoothedSDP.Selection
import SmoothedSDP.PolynomialData

/-!
# Encoding the active systems from selected observations

The code consists of two subsets of the deterministic constraints.
For a fixed set of selected rows r, the square equations use only
the data indexed by r. The objective and shifts are fixed in advance.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset MvPolynomial SmoothedSDP.Roots

structure Catalogue (F : Subfield ℝ) (I Ω : Type) (d M N E D C : ℕ) where
  S : Finset (Fin d)
  size : S.card ≤ E
  p : Tags M N (I × Ω) → MvPolynomial (Fin d) F
  deg : ∀ i, ∀ b ∈ (p i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C
  dep : ∀ i, ∀ x y, (∀ j ∈ S, x j = y j) →
    system F p x (.inl (.inl i)) = system F p y (.inl (.inl i))
  z : Fin d ⊕ Tags M N I → ℝ
  independent : AlgebraicIndependent F z
  unit : ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1

namespace Catalogue
variable {F : Subfield ℝ} {I Ω : Type} {d M N E D C J P : ℕ}
variable (A : Catalogue F I Ω d M N E D C)

/-- Index only admissible active systems, including the zero-dimensional case. -/
abbrev Code (M N E d k : ℕ) :=
  {u : ↥(activeSubsets M E) × Finset (Fin N) //
    u.1.val.card + u.2.card + k ≤ d}

theorem codes_le (hd : d ≤ J) (hp : 1 ≤ P) (hn : N ≤ J * P) (k : ℕ) :
    Fintype.card (Code M N E d k) ≤ (3 * (M + 1))^E * (3 * P)^J := by
  let f : Code M N E d k → ActiveLabel M N 1 E J := fun u =>
    ⟨fun _ => 0, u.val.1, u.val.2, by
      simp only [activeSubsets, mem_filter, mem_powerset, subset_univ, true_and]
      have := u.property
      omega⟩
  have hi : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun t => t.2.1) he) (congrArg (fun t => t.2.2.val) he)
  simpa only [one_pow, one_mul] using
    (Fintype.card_le_of_injective f hi).trans (active_label_bound hp hn)

def equations (l : ℕ) (r : Finset I) (y : ↥r → Ω) (u : Code M N E d r.card) :
    ActiveSystem d E D (C + 1) where
  a := u.val.1.val.card + u.val.2.card + r.card
  active_le := u.property
  distinguished := A.S
  dist_le := A.size
  f := shiftedSystem F (lagrange F (A.p ∘ selectData u.val.1.val u.val.2 r y))
    (target A.z l (select u.val.1.val u.val.2 r))
  degree := shifted_lagrange_degree F _ _ A.S fun _ => A.deg _

def family : Systems I Ω d E D (C + 1) := fun l r y =>
  ⟨Fintype.card (Code M N E d r.card), A.equations l r y ∘ (Fintype.equivFin _).symm⟩

/-- Instantiate the entire constraint family on any hypothetical sample. -/
def full (v : I → Ω) : Tags M N I → MvPolynomial (Fin d) F :=
  A.p ∘ Sum.map id (fun i => (i, v i))

def rhs (l : ℕ) (i : Tags M N I) := relax l (A.z (.inr i))

def region (l : ℕ) (v : I → Ω) :=
  {x | ∀ b, system F (A.full v) x b ≤ A.rhs l b}

/-- An optimizer occurs on a list specified by its own tight row set.
The proof constructs its label from active constraints and uses regularity
to show that the label satisfies both cardinality restrictions. -/
theorem on_list [Finite I] (l : ℕ) (v : I → Ω)
    (x : Fin d → ℝ) (hx : x ∈ A.region l v)
    (hmin : IsLocalMinOn (fun y => (fun j => A.z (.inl j)) ⬝ᵥ y) (A.region l v) x)
    {K : Type} (project : (Fin d → ℝ) → Option K) (q : K) (hq : project x = some q) :
    ∃ r : Finset I, r.card ≤ d ∧
      (A.family l r (fun i => v i.val)).realizes project q ∧
      ∀ i : ↥r, system F (A.full v) x (.inr i.val) = A.rhs l (.inr i.val) := by
  classical
  letI := Fintype.ofFinite I
  let tight := fun i => system F (A.full v) x i = A.rhs l i
  let s := univ.filter (fun i => tight (.inl (.inl i)))
  let t := univ.filter (fun i => tight (.inl (.inr i)))
  let r := univ.filter (fun i => tight (.inr i))
  have he (i) : i ∈ Set.range (select s t r) ↔ tight i := by
    rcases i with (i | i) | i
    · rw [range_select_left]
      simp [s]
    · rw [range_select_right]
      simp [t]
    · rw [range_select_row]
      simp [r]
  obtain ⟨ha, hdep, μ, hμ⟩ :=
    critical_point A.independent l (A.full v) (select s t r) x hx hmin he
  obtain ⟨T, hT, ht⟩ := select_count s t r
  have hs : s.card ≤ E := by
    rw [← hT]
    apply le_trans _ A.size
    apply hdep T A.S
    intro i hi a b hab
    obtain ⟨j, hj⟩ := ht i hi
    rw [hj]
    exact A.dep j a b hab
  have hm : s ∈ activeSubsets M E := by simp [activeSubsets, hs]
  let u : Code M N E d r.card := ⟨(⟨s, hm⟩, t), ha⟩
  refine ⟨r, by omega, ?_, fun i => (he _).mp ((range_select_row _ _ _ _).mpr i.property)⟩
  let f := Fintype.equivFin (Code M N E d r.card)
  refine ⟨f u, ?_⟩
  change (A.equations l r (fun i => v i.val) (f.symm (f u))).realizes project q
  rw [Equiv.symm_apply_apply]
  refine ⟨Sum.elim x μ, ?_, hq⟩
  change Sum.elim x μ ∈ regularRoots
    (shiftedSystem F (lagrange F (A.p ∘ selectData s t r (fun i => v i.val)))
      (target A.z l (select s t r)))
  rw [selectData_comp]
  exact hμ

end Catalogue
end SmoothedSDP.Multi
