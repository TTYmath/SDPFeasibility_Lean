import SmoothedSDP.Catalogue

/-!
# From critical points to exact deterministic compression

The relaxed sets of the polynomial catalogue lie in a common compact
set H. A minimum over the full Euclidean feasible set therefore exists,
even if the inequalities describing H are redundant.
-/

noncomputable section
namespace SmoothedSDP.Multi.Catalogue
open Finset MvPolynomial SmoothedSDP.Roots

variable {F : Subfield ℝ} {I Ω : Type} {d M N E D C J P : ℕ}
variable (A : Catalogue F I Ω d M N E D C)
variable (H : Set (Fin d → ℝ))

/-- One constraint per row. Squaring the numerator and denominator
allows both the lower and the upper tests to use this format. -/
def tests : Inequalities I Ω ↥H where
  D := Fin M ⊕ Fin N
  B := fun _ _ => Unit
  G := fun _ _ _ => Unit
  finiteB := fun _ _ => inferInstance
  finiteG := fun _ _ _ => inferInstance
  domain := fun b x => system F A.p x.val (.inl b)
  row := fun i z _ _ x => system F A.p x.val (.inr (i,z))
  domainShift := fun b => A.z (.inr (.inl b))
  rowShift := fun i _ _ _ => A.z (.inr (.inr i))
  domain_cont := fun b =>
    (aeval_contDiff F (A.p (.inl b))).continuous.comp continuous_subtype_val
  row_cont := fun i z _ _ =>
    (aeval_contDiff F (A.p (.inr (i,z)))).continuous.comp continuous_subtype_val
  domain_nonneg := fun _ => (A.unit _).1.le
  row_nonneg := fun _ _ _ _ => (A.unit _).1.le

theorem rhs_eq (l : ℕ) (i : Tags M N I) :
    A.rhs l i = 1 / ((l : ℝ) + 1) * A.z (.inr i) := by
  unfold rhs relax
  ring

theorem feasible_iff (l : ℕ) (v : I → Ω) (x : ↥H) :
    (A.tests H).closedTests.feasible (1 / ((l : ℝ) + 1)) v x ↔ x.val ∈ A.region l v := by
  constructor
  · rintro ⟨hg, hr⟩ (b | i) <;> rw [rhs_eq]
    · exact hg b
    · obtain ⟨_, h⟩ := hr i
      exact h ()
  · intro h
    refine ⟨fun b => ?_, fun i => ⟨(), fun _ => ?_⟩⟩
    · have hh := h (.inl b)
      rw [rhs_eq] at hh
      exact hh
    · have hh := h (.inr i)
      rw [rhs_eq] at hh
      exact hh

def project (x : Fin d → ℝ) : Option ↥H := by
  classical
  exact if hx : x ∈ H then some ⟨x, hx⟩ else none

theorem region_closed (l : ℕ) (v : I → Ω) : IsClosed (A.region l v) := by
  unfold region
  rw [Set.setOf_forall]
  exact isClosed_iInter (fun b =>
    isClosed_le (aeval_contDiff F (A.full v b)).continuous continuous_const)

/-- It suffices to enclose the deterministic domain with shifts at most one. -/
def contains : Prop :=
  ∀ x, (∀ b, system F A.p x (.inl b) ≤ 1) → x ∈ H

theorem inside (hh : A.contains H) (l : ℕ) (v : I → Ω) : A.region l v ⊆ H := by
  intro x hx
  apply hh
  intro b
  exact (hx (.inl b)).trans (relax_lt_one (A.unit _).2 l).le

theorem optimizer [Finite I] (hc : IsCompact H) (hh : A.contains H) (l : ℕ) (v : I → Ω)
    (hf : ∃ q, (A.tests H).closedTests.feasible (1 / ((l : ℝ) + 1)) v q) :
    ∃ r : Finset I, r.card ≤ d ∧ ∃ q,
      (A.family l r (fun i => v i.val)).realizes (project H) q ∧
      (A.tests H).closedTests.witness (1 / ((l : ℝ) + 1)) v r q := by
  classical
  obtain ⟨w, hw⟩ := hf
  have ht := hc.of_isClosed_subset (A.region_closed l v) (A.inside H hh l v)
  have hne : (A.region l v).Nonempty := ⟨w.val, (A.feasible_iff H l v w).mp hw⟩
  have hcont : Continuous (fun y : Fin d → ℝ => (fun j => A.z (.inl j)) ⬝ᵥ y) := by
    unfold dotProduct
    fun_prop
  obtain ⟨x, hx, hm⟩ := ht.exists_isMinOn hne hcont.continuousOn
  let q : ↥H := ⟨x, A.inside H hh l v hx⟩
  have hq : project H x = some q := dif_pos q.property
  obtain ⟨r, hr, hq', htight⟩ := A.on_list l v x hx hm.localize (project H) q hq
  refine ⟨r, hr, q, hq', (A.feasible_iff H l v q).mpr hx, fun i => ?_⟩
  have hi := htight i
  rw [rhs_eq] at hi
  exact ⟨(), fun _ => hi.le, (), hi⟩

theorem compressed [Finite I] [Finite Ω] (hc : IsCompact H) (hh : A.contains H)
    (hd : d ≤ J) (hp : 1 ≤ P) (hn : N ≤ J * P) (hD : 1 ≤ D) :
    Compressed (A.tests H).closedTests.pass
      (fun q i z => ((0 : ℝ), q.val) ∈ (A.tests H).closedTests.tight i z)
      d (capacity M E J P D C) := by
  letI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hc
  exact compressed_of_regular_points (A.tests H) hd hD (Nat.succ_pos C) _
    (fun _ _ _ _ h => h) (project H) A.family _
    (fun _ _ _ _ => codes_le hd hp hn _) (A.optimizer H hc hh)

end SmoothedSDP.Multi.Catalogue
