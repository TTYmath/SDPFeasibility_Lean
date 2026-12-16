import SmoothedSDP.Stages
import SmoothedSDP.CompactCandidates

/-!
# From compact candidate limits to the finite-row compression hypothesis

The probabilistic stage argument works on the exact deterministic domain.
The relaxed candidates may live anywhere in a fixed larger compact space.
This file connects the two by passing to limits before restricting the lists
to the exact domain.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {I Ω K : Type} [TopologicalSpace K]

/-- The exact parameter domain at this stage. It may be empty. -/
abbrev ClosedTests.Point (T : ClosedTests I Ω K) :=
  {q : K // ((0 : ℝ), q) ∈ T.domain}

/-- Row predicate on the exact domain, including either kind of test. -/
def ClosedTests.pass (T : ClosedTests I Ω K) (q : T.Point) (i : I) (z : Ω) : Prop :=
  ((0 : ℝ), q.val) ∈ T.test i z

/-- Place the limit lists in the exact domain. The only extra geometric
requirement is that any passing tight test implies the upper test. -/
theorem ClosedTests.compressed {T : ClosedTests I Ω K} {A : Finset (Finset I)}
    {C d : ℕ} {S : CandidateLists I Ω K} (h : T.covers A C S)
    (size : ∀ s ∈ A, s.card ≤ d) (U : T.Point → I → Ω → Prop)
    (upper : ∀ q i z, T.pass q i z → ((0 : ℝ), q.val) ∈ T.tight i z → U q i z) :
    Compressed T.pass U d C := by
  classical
  let toPoint (s : Finset I) (y : ↥s → Ω) (q : ↥(S s y)) : T.Point :=
    ⟨q.val, (h.2.1 s y q.val q.property).2.1⟩
  let L : CandidateLists I Ω T.Point := fun s y => (S s y).attach.image (toPoint s y)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro s y
    exact card_image_le.trans (card_attach.le.trans (h.1 s y))
  · intro s y q hq i
    obtain ⟨v, _, rfl⟩ := mem_image.mp hq
    obtain ⟨hp, ht⟩ := (h.2.1 s y v.val v.property).2.2 i
    exact upper (toPoint s y v) i.val (y i) hp ht
  · rintro x ⟨q, hq⟩
    obtain ⟨s, hs, v, hv, hw⟩ := h.2.2 x ⟨q.val, q.property, hq⟩
    refine ⟨s, size s hs, toPoint s (fun i => x i.val) ⟨v, hv⟩, ?_, hw.2⟩
    exact mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩

section Compact
variable [Finite I] [Finite Ω] [FirstCountableTopology K] [CompactSpace K]

/-- Uniform bounds on the sizes of the relaxed lists give compression
on the exact domain, with no increase in the number of candidates. -/
theorem compact_compressed (T : ClosedTests I Ω K) (A : Finset (Finset I))
    (d C : ℕ) (size : ∀ s ∈ A, s.card ≤ d)
    (U : T.Point → I → Ω → Prop)
    (upper : ∀ q i z, T.pass q i z → ((0 : ℝ), q.val) ∈ T.tight i z → U q i z)
    (lists : ℕ → CandidateLists I Ω K)
    (bound : ∀ l s y, (lists l s y).card ≤ C)
    (approx : ∀ x, (∃ q, T.feasible 0 x q) → ∀ l : ℕ,
      ∃ s ∈ A, ∃ q ∈ lists l s (fun i => x i.val), T.witness (1 / ((l : ℝ) + 1)) x s q) :
    Compressed T.pass U d C := by
  obtain ⟨_, h⟩ := compact_candidate_sets T A C lists bound approx
  exact ClosedTests.compressed h size U upper

/-- With continuous inequalities and nonnegative shifts it suffices to
supply a candidate for each nonempty relaxed system. This is where the
separate algebraic active-set argument enters. -/
theorem Inequalities.compressed (F : Inequalities I Ω K) (A : Finset (Finset I))
    (d C : ℕ) (size : ∀ s ∈ A, s.card ≤ d)
    (U : F.closedTests.Point → I → Ω → Prop)
    (upper : ∀ q i z, F.closedTests.pass q i z →
      ((0 : ℝ), q.val) ∈ F.closedTests.tight i z → U q i z)
    (lists : ℕ → CandidateLists I Ω K)
    (bound : ∀ l s y, (lists l s y).card ≤ C)
    (active : ∀ (l : ℕ) x, (∃ q, F.closedTests.feasible (1 / ((l : ℝ) + 1)) x q) →
      ∃ s ∈ A, ∃ q ∈ lists l s (fun i => x i.val),
        F.closedTests.witness (1 / ((l : ℝ) + 1)) x s q) :
    Compressed F.closedTests.pass U d C := by
  apply compact_compressed F.closedTests A d C size U upper lists bound
  rintro x ⟨q, hq⟩ l
  exact active l x ⟨q, F.relax (by positivity) hq⟩

end Compact


omit [TopologicalSpace K] in
/-- Transport the exact-domain result to a stage using an equivalent
representation of its parameters. Only the tests must be preserved.
The equivalence is independent of the sampled rows. -/
theorem Compressed.relabel {Y : Type} {P U : K → I → Ω → Prop}
    {P' U' : Y → I → Ω → Prop} {d C : ℕ}
    (h : Compressed P U d C) (e : K ≃ Y)
    (test : ∀ q i z, P q i z ↔ P' (e q) i z)
    (upper : ∀ q i z, U q i z → U' (e q) i z) : Compressed P' U' d C := by
  classical
  obtain ⟨S, hs, hu, hc⟩ := h
  refine ⟨fun s y => (S s y).image e, fun s y => card_image_le.trans (hs s y), ?_, ?_⟩
  · intro s y v hv i
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    exact upper q _ _ (hu s y q hq i)
  · rintro x ⟨v, hv⟩
    have hq : ∀ i, P (e.symm v) i (x i) := by
      intro i
      rw [test, e.apply_symm_apply]
      exact hv i
    obtain ⟨s, hsize, q, hmem, hp⟩ := hc x ⟨e.symm v, hq⟩
    exact ⟨s, hsize, e q, mem_image_of_mem _ hmem, fun i => (test q _ _).mp (hp i)⟩

end SmoothedSDP.Multi

