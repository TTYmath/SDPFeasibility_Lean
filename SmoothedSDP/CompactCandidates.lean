import SmoothedSDP.Candidates

/-!
# Simultaneous limits of row-dependent candidate lists

This file treats the compactness step in the last paragraph of Lemma 10.
The ambient space K is a fixed compact box. The actual domain may be a
smaller closed set and may expand during relaxation. Every list is indexed
by the selected row indices and their observed values alone.

The input is a uniform bound on the number of candidate slots and coverage
of every feasible system at positive relaxation levels. The proof takes a
single subsequence for *all* the slots, before fixing the complete row data.
A selected set and slot that recur along this subsequence give a feasible
limit with the selected tests tight. No regularity or root-counting theorem
is used to construct the input lists here.
-/

noncomputable section
namespace SmoothedSDP.Multi

open Filter Finset Topology

/-- The first coordinate is the relaxation parameter. Level zero gives
the unrelaxed system. Joint closedness lets the parameters and the level
vary simultaneously. -/
structure ClosedTests (I Ω K : Type*) [TopologicalSpace K] where
  domain : Set (ℝ × K)
  test : I → Ω → Set (ℝ × K)
  tight : I → Ω → Set (ℝ × K)
  domain_closed : IsClosed domain
  test_closed : ∀ i z, IsClosed (test i z)
  tight_closed : ∀ i z, IsClosed (tight i z)

variable {I Ω K : Type*} [TopologicalSpace K]

/-- All the tests and the deterministic domain constraints. -/
def ClosedTests.feasible (T : ClosedTests I Ω K) (t : ℝ) (x : I → Ω) (q : K) : Prop :=
  (t, q) ∈ T.domain ∧ ∀ i, (t, q) ∈ T.test i (x i)

/-- The active row tests. No observations outside s are available here. -/
def ClosedTests.selected (T : ClosedTests I Ω K) (t : ℝ) (s : Finset I)
    (y : ↥s → Ω) (q : K) : Prop :=
  (t, q) ∈ T.domain ∧ ∀ i : ↥s, (t, q) ∈ T.test i.val (y i) ∧ (t, q) ∈ T.tight i.val (y i)

/-- The witness required at a relaxation level, on the full observations. -/
def ClosedTests.witness (T : ClosedTests I Ω K) (t : ℝ) (x : I → Ω)
    (s : Finset I) (q : K) : Prop :=
  T.feasible t x q ∧ ∀ i : ↥s, (t, q) ∈ T.tight i.val (x i.val)

theorem ClosedTests.witness_selected {T : ClosedTests I Ω K} {t : ℝ}
    {x : I → Ω} {s : Finset I} {q : K} (h : T.witness t x s q) :
    T.selected t s (fun i => x i.val) q :=
  ⟨h.1.1, fun i => ⟨h.1.2 i.val, h.2 i⟩⟩

/-- A witness need only recur infinitely often along the common sequence.
The value of t may vary and the approximants need not lie in the exact domain. -/
theorem ClosedTests.witness_limit {T : ClosedTests I Ω K} {s : Finset I} {x : I → Ω}
    {t : ℕ → ℝ} {v : ℕ → K} {q : K}
    (ht : Tendsto t atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 q))
    (h : ∃ᶠ n in atTop, T.witness (t n) x s (v n)) : T.witness 0 x s q := by
  have htv := ht.prodMk_nhds hv
  exact ⟨⟨T.domain_closed.mem_of_frequently_of_tendsto (h.mono fun _ hn => hn.1.1) htv,
    fun i => (T.test_closed i (x i)).mem_of_frequently_of_tendsto
      (h.mono fun _ hn => hn.1.2 i) htv⟩,
    fun i => (T.tight_closed i.val (x i.val)).mem_of_frequently_of_tendsto
      (h.mono fun _ hn => hn.2 i) htv⟩

/-- A slot is addressed by a selected set, its observations and the slot index. -/
abbrev CandidateSlots (I Ω K : Type*) (C : ℕ) :=
  (s : Finset I) → (↥s → Ω) → Fin C → K

/-- Finite candidate lists indexed by exactly the data that have been exposed. -/
abbrev CandidateLists (I Ω K : Type*) := (s : Finset I) → (↥s → Ω) → Finset K

/-- The conclusion used when averaging over unexposed rows. -/
def ClosedTests.covers (T : ClosedTests I Ω K) (A : Finset (Finset I)) (C : ℕ)
    (S : CandidateLists I Ω K) : Prop :=
  (∀ s y, (S s y).card ≤ C) ∧
  (∀ s y, ∀ q ∈ S s y, s ∈ A ∧ T.selected 0 s y q) ∧
  ∀ x, (∃ q, T.feasible 0 x q) →
    ∃ s ∈ A, ∃ q ∈ S s (fun i => x i.val), T.feasible 0 x q

section Compact

variable [Finite I] [Finite Ω] [FirstCountableTopology K] [CompactSpace K] {C : ℕ}

/-- A single subsequence works for every possible selected input and every slot.
Compactness is applied to the finite product of all the ambient boxes. -/
theorem simultaneous_subsequence (slots : ℕ → CandidateSlots I Ω K C) :
    ∃ (v : CandidateSlots I Ω K C) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ s y k, Tendsto (fun n => slots (φ n) s y k) atTop (𝓝 (v s y k)) := by
  classical
  obtain ⟨v, φ, hφ, h⟩ := CompactSpace.tendsto_subseq slots
  exact ⟨v, φ, hφ, fun s y k =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h s) y) k⟩


/-- The limit table covers all feasible systems at once. The finite
pigeonhole argument is applied separately to each system only after the
common table and subsequence have been fixed. -/
theorem limit_slots (T : ClosedTests I Ω K) (A : Finset (Finset I))
    (slots : ℕ → CandidateSlots I Ω K C)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (approx : ∀ x, (∃ q, T.feasible 0 x q) → ∀ᶠ l in atTop,
      ∃ s ∈ A, ∃ k, T.witness (t l) x s (slots l s (fun i => x i.val) k)) :
    ∃ v : CandidateSlots I Ω K C, ∀ x, (∃ q, T.feasible 0 x q) →
      ∃ s ∈ A, ∃ k, T.witness 0 x s (v s (fun i => x i.val) k) := by
  obtain ⟨v, φ, hφ, hv⟩ := simultaneous_subsequence slots
  refine ⟨v, fun x hx => ?_⟩
  have h : ∃ᶠ n in atTop, ∃ s ∈ A, ∃ k,
      T.witness (t (φ n)) x s (slots (φ n) s (fun i => x i.val) k) :=
    (hφ.tendsto_atTop.eventually (approx x hx)).frequently
  obtain ⟨s, hs, hrec⟩ := (frequently_exists_finset A).mp h
  obtain ⟨k, hk⟩ := frequently_exists.mp hrec
  exact ⟨s, hs, k, ClosedTests.witness_limit (ht.comp hφ.tendsto_atTop)
    (hv s (fun i => x i.val) k) hk⟩

/-- Removing duplicate limits and discarding slots that do not have the
selected tests tight leaves a list of at most C elements. The filter has
no access to the unselected data. -/
theorem compact_candidates_of_tendsto (T : ClosedTests I Ω K) (A : Finset (Finset I))
    (slots : ℕ → CandidateSlots I Ω K C)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (approx : ∀ x, (∃ q, T.feasible 0 x q) → ∀ᶠ l in atTop,
      ∃ s ∈ A, ∃ k, T.witness (t l) x s (slots l s (fun i => x i.val) k)) :
    ∃ S : CandidateLists I Ω K, T.covers A C S := by
  classical
  obtain ⟨v, hv⟩ := limit_slots T A slots ht approx
  let S : CandidateLists I Ω K := fun s y =>
    (univ.image (v s y)).filter (fun q => s ∈ A ∧ T.selected 0 s y q)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro s y
    calc
      (S s y).card ≤ (univ.image (v s y)).card := card_filter_le _ _
      _ ≤ (univ : Finset (Fin C)).card := card_image_le
      _ = C := by simp
  · intro s y q hq
    exact (mem_filter.mp hq).2
  · intro x hx
    obtain ⟨s, hs, k, hk⟩ := hv x hx
    refine ⟨s, hs, v s (fun i => x i.val) k, ?_, hk.1⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨k, mem_univ _, rfl⟩, hs,
      ClosedTests.witness_selected hk⟩

/-- Relaxation t = 1/(l+1) as used in the paper. -/
theorem compact_candidates (T : ClosedTests I Ω K) (A : Finset (Finset I))
    (slots : ℕ → CandidateSlots I Ω K C)
    (approx : ∀ x, (∃ q, T.feasible 0 x q) → ∀ l : ℕ,
      ∃ s ∈ A, ∃ k, T.witness (1 / ((l : ℝ) + 1)) x s (slots l s (fun i => x i.val) k)) :
    ∃ S : CandidateLists I Ω K, T.covers A C S :=
  compact_candidates_of_tendsto T A slots tendsto_one_div_add_atTop_nhds_zero_nat
    (fun x hx => Eventually.of_forall (approx x hx))

end Compact


omit [TopologicalSpace K] in
private theorem pad_candidates {C : ℕ} (q₀ : K) (S : Finset K) (h : S.card ≤ C) :
    ∃ v : Fin C → K, ∀ q ∈ S, ∃ k, v k = q := by
  let e : ↥S ↪ Fin C := S.equivFin.toEmbedding.trans (Fin.castLEEmb h)
  refine ⟨Function.extend e Subtype.val (fun _ => q₀), ?_⟩
  intro q hq
  exact ⟨e ⟨q, hq⟩, e.injective.extend_apply Subtype.val (fun _ => q₀) ⟨q, hq⟩⟩

/-- Lists of varying lengths can be padded before extracting a subsequence.
Empty lists, zero capacity and an empty ambient space are allowed. -/
theorem compact_candidate_sets [Finite I] [Finite Ω] [FirstCountableTopology K]
    [CompactSpace K] (T : ClosedTests I Ω K) (A : Finset (Finset I)) (C : ℕ)
    (lists : ℕ → CandidateLists I Ω K)
    (bound : ∀ l s y, (lists l s y).card ≤ C)
    (approx : ∀ x, (∃ q, T.feasible 0 x q) → ∀ l : ℕ,
      ∃ s ∈ A, ∃ q ∈ lists l s (fun i => x i.val), T.witness (1 / ((l : ℝ) + 1)) x s q) :
    ∃ S : CandidateLists I Ω K, T.covers A C S := by
  classical
  by_cases hK : Nonempty K
  · obtain ⟨q₀⟩ := hK
    have hp (l : ℕ) (s : Finset I) (y : ↥s → Ω) :=
      pad_candidates q₀ (lists l s y) (bound l s y)
    let slots : ℕ → CandidateSlots I Ω K C :=
      fun l s y => Classical.choose (hp l s y)
    apply compact_candidates T A slots
    intro x hx l
    obtain ⟨s, hs, q, hq, hw⟩ := approx x hx l
    obtain ⟨k, hk⟩ := Classical.choose_spec (hp l s (fun i => x i.val)) q hq
    refine ⟨s, hs, k, ?_⟩
    change slots l s (fun i => x i.val) k = q at hk
    rwa [hk]
  · refine ⟨fun _ _ => ∅, by simp, by simp, ?_⟩
    rintro x ⟨q, _⟩
    exact (hK ⟨q⟩).elim



/-- Weak inequalities on the ambient box, shifted by an amount tτ.
A row (i,z) can choose a sign branch b. Each branch requires all its
inequalities. In particular an upper test can have a single branch and
a lower test the two alternatives for the sign of the residual. The
functions need only be continuous after denominators have been cleared. -/
structure Inequalities (I Ω K : Type*) [TopologicalSpace K] where
  D : Type
  B : I → Ω → Type
  G : (i : I) → (z : Ω) → B i z → Type
  finiteB : ∀ i z, Finite (B i z)
  finiteG : ∀ i z b, Finite (G i z b)
  domain : D → K → ℝ
  row : (i : I) → (z : Ω) → (b : B i z) → G i z b → K → ℝ
  domainShift : D → ℝ
  rowShift : (i : I) → (z : Ω) → (b : B i z) → G i z b → ℝ
  domain_cont : ∀ d, Continuous (domain d)
  row_cont : ∀ i z b g, Continuous (row i z b g)
  domain_nonneg : ∀ d, 0 ≤ domainShift d
  row_nonneg : ∀ i z b g, 0 ≤ rowShift i z b g

namespace Inequalities
variable (F : Inequalities I Ω K)

/-- The selected row must have at least one tight inequality in a
feasible branch. This relation remains closed as the shift goes to zero. -/
def closedTests : ClosedTests I Ω K where
  domain := {p | ∀ d, F.domain d p.2 ≤ p.1 * F.domainShift d}
  test i z := {p | ∃ b, ∀ g, F.row i z b g p.2 ≤ p.1 * F.rowShift i z b g}
  tight i z := {p | ∃ b, (∀ g, F.row i z b g p.2 ≤ p.1 * F.rowShift i z b g) ∧
    ∃ g, F.row i z b g p.2 = p.1 * F.rowShift i z b g}
  domain_closed := by
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun d => isClosed_le ((F.domain_cont d).comp continuous_snd)
      (continuous_fst.mul continuous_const))
  test_closed i z := by
    letI := F.finiteB i z
    rw [Set.setOf_exists]
    refine isClosed_iUnion_of_finite (fun b => ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun g => isClosed_le ((F.row_cont i z b g).comp continuous_snd)
      (continuous_fst.mul continuous_const))
  tight_closed i z := by
    letI := F.finiteB i z
    rw [Set.setOf_exists]
    refine isClosed_iUnion_of_finite (fun b => ?_)
    letI := F.finiteG i z b
    rw [Set.setOf_and, Set.setOf_forall, Set.setOf_exists]
    exact (isClosed_iInter (fun g => isClosed_le ((F.row_cont i z b g).comp continuous_snd)
      (continuous_fst.mul continuous_const))).inter
        (isClosed_iUnion_of_finite (fun g => isClosed_eq ((F.row_cont i z b g).comp continuous_snd)
          (continuous_fst.mul continuous_const)))

/-- Nonnegative shifts preserve every feasible point, using the same
sign choices. Only the minimizing candidate may need to change. -/
theorem relax {t : ℝ} (ht : 0 ≤ t) {x : I → Ω} {q : K}
    (h : F.closedTests.feasible 0 x q) : F.closedTests.feasible t x q := by
  constructor
  · intro d
    exact (h.1 d).trans (mul_le_mul_of_nonneg_right ht (F.domain_nonneg d))
  · intro i
    obtain ⟨b, hb⟩ := h.2 i
    exact ⟨b, fun g => (hb g).trans (mul_le_mul_of_nonneg_right ht (F.row_nonneg _ _ b g))⟩

end Inequalities
end SmoothedSDP.Multi

