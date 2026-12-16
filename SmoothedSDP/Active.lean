import SmoothedSDP.Bidegree
import SmoothedSDP.Compression
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From regular active systems to row-dependent candidates

For fixed exposed data, every label describes a square polynomial system
in d point coordinates and a multiplier coordinates, where a ≤ d can vary
with the label. Only the point coordinates may be distinguished. A candidate
is obtained by forgetting the multipliers and retaining points in a fixed
compact ambient set.

The bridge assumes that every nonempty relaxed system has a witness among
the regular roots of the indicated systems. It does not assume that the roots
are finite or that the resulting lists have a cardinality bound.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset MvPolynomial SmoothedSDP.Roots

/-- One square system for a choice of active constraints. The two blocks
of unknowns are the point and its multipliers. -/
structure ActiveSystem (d E D C : ℕ) where
  a : ℕ
  active_le : a ≤ d
  distinguished : Finset (Fin d)
  dist_le : distinguished.card ≤ E
  f : (Fin d ⊕ Fin a) → MvPolynomial (Fin d ⊕ Fin a) ℝ
  degree : ∀ i, ∀ b ∈ (f i).support,
    let S := distinguished.image (Sum.inl : Fin d → Fin d ⊕ Fin a)
    (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C

variable {d E D C J : ℕ} {K : Type}

/-- A point in the ambient box obtained by projecting a regular root.
The map project returns none for coordinates outside the box. -/
def ActiveSystem.realizes (F : ActiveSystem d E D C)
    (project : (Fin d → ℝ) → Option K) (q : K) : Prop :=
  ∃ x ∈ regularRoots F.f, project (fun i => x (Sum.inl i)) = some q

/-- A single active system contributes at most D^E (3C)^(2J) distinct
candidates. Projection can discard roots and identify duplicates. -/
theorem ActiveSystem.candidates (F : ActiveSystem d E D C)
    (hd : d ≤ J) (hD : 1 ≤ D) (hC : 1 ≤ C) (project : (Fin d → ℝ) → Option K) :
    ∃ S : Finset K, S.card ≤ D^E * (3 * C)^(2 * J) ∧
      ∀ q, q ∈ S ↔ F.realizes project q := by
  classical
  let B := F.distinguished.image (Sum.inl : Fin d → Fin d ⊕ Fin F.a)
  have hB : B.card ≤ E := card_image_le.trans F.dist_le
  have hn : Fintype.card (Fin d ⊕ Fin F.a) ≤ 2 * J := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have := F.active_le
    omega
  obtain ⟨hfin, hcount⟩ := active_root_bound (f := F.f) B hD hC hB hn F.degree
  let P := fun x : Fin d ⊕ Fin F.a → ℝ => (project (fun i => x (Sum.inl i))).toFinset
  refine ⟨hfin.toFinset.biUnion P, ?_, ?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ hfin.toFinset, 1 := by
        refine sum_le_sum (fun x _ => ?_)
        unfold P
        rw [Option.card_toFinset]
        cases project (fun i => x (Sum.inl i)) <;> simp
      _ = (regularRoots F.f).ncard := by rw [Set.ncard_eq_toFinset_card _ hfin]; simp
      _ ≤ _ := hcount
  · intro q
    simp only [mem_biUnion, Set.Finite.mem_toFinset, P, Option.mem_toFinset,
      ActiveSystem.realizes, Option.mem_def]

/-- Labels may enumerate the possible signs and active domain constraints
for the same exposed row data. Different labels can have different numbers
of multipliers. -/
structure ActiveFamily (d E D C : ℕ) where
  size : ℕ
  system : Fin size → ActiveSystem d E D C

def ActiveFamily.realizes (F : ActiveFamily d E D C)
    (project : (Fin d → ℝ) → Option K) (q : K) : Prop :=
  ∃ i, (F.system i).realizes project q

/-- The candidate list for one selection of exposed rows is a union over
the active labels. -/
theorem ActiveFamily.candidates (F : ActiveFamily d E D C)
    (hd : d ≤ J) (hD : 1 ≤ D) (hC : 1 ≤ C) (project : (Fin d → ℝ) → Option K) :
    ∃ S : Finset K, S.card ≤ F.size * (D^E * (3 * C)^(2 * J)) ∧
      ∀ q, q ∈ S ↔ F.realizes project q := by
  classical
  choose lists hsize hmem using fun i => (F.system i).candidates hd hD hC project
  refine ⟨univ.biUnion lists, ?_, ?_⟩
  · apply card_biUnion_le.trans
    simpa using (sum_le_sum (s := univ) (fun i _ => hsize i))
  · intro q
    simp only [mem_biUnion, mem_univ, true_and, hmem, ActiveFamily.realizes]



/-- Each family is specified using only the relaxation level and the data
of the selected rows. In particular the polynomial system cannot be
chosen as a function of the unexposed rows. -/
abbrev Systems (I Ω : Type) (d E D C : ℕ) :=
  ℕ → (s : Finset I) → (↥s → Ω) → ActiveFamily d E D C

section Compression
variable {I Ω : Type} [Finite I] [Finite Ω] [TopologicalSpace K]
  [FirstCountableTopology K] [CompactSpace K]

/-- Given a regular active-system witness for every nonempty relaxation,
the exact-domain row compression property follows with an explicit count.
The family size is bounded by B for each admissible selection s.
All constraints, including their shifts, are deterministic. -/
theorem compressed_of_regular_points
    (T : Inequalities I Ω K) (hd : d ≤ J) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (U : T.closedTests.Point → I → Ω → Prop)
    (upper : ∀ q i z, T.closedTests.pass q i z →
      ((0 : ℝ), q.val) ∈ T.closedTests.tight i z → U q i z)
    (project : (Fin d → ℝ) → Option K) (F : Systems I Ω d E D C)
    (B : ℕ) (hB : ∀ l s y, s.card ≤ d → (F l s y).size ≤ B)
    (active : ∀ (l : ℕ) x, (∃ q, T.closedTests.feasible (1 / ((l : ℝ) + 1)) x q) →
      ∃ s : Finset I, s.card ≤ d ∧ ∃ q, (F l s (fun i => x i.val)).realizes project q ∧
        T.closedTests.witness (1 / ((l : ℝ) + 1)) x s q) :
    Compressed T.closedTests.pass U d (B * (D^E * (3 * C)^(2 * J))) := by
  classical
  letI := Fintype.ofFinite I
  let A := {s : Finset I | s.card ≤ d}.toFinset
  have hA (s : Finset I) : s ∈ A ↔ s.card ≤ d := by simp [A]
  have hfamily (l : ℕ) (s : Finset I) (y : ↥s → Ω) :=
    (F l s y).candidates hd hD hC project
  let lists : ℕ → CandidateLists I Ω K := fun l s y =>
    if s.card ≤ d then Classical.choose (hfamily l s y) else ∅
  refine T.compressed A d _ (fun s hs => (hA s).mp hs) U upper lists ?_ ?_
  · intro l s y
    by_cases hs : s.card ≤ d
    · rw [show lists l s y = _ from if_pos hs]
      exact (Classical.choose_spec (hfamily l s y)).1.trans
        (Nat.mul_le_mul_right _ (hB l s y hs))
    · simp [lists, hs]
  · intro l x hx
    obtain ⟨s, hs, q, hq, hw⟩ := active l x hx
    refine ⟨s, (hA s).mpr hs, q, ?_, hw⟩
    unfold lists
    rw [if_pos hs]
    exact ((Classical.choose_spec (hfamily l s (fun i => x i.val))).2 q).mpr hq

end Compression


/-- Active choices from a catalogue of N constraints. -/
def activeSubsets (N k : ℕ) : Finset (Finset (Fin N)) :=
  univ.powerset.filter fun s => s.card ≤ k

/-- If N ≤ kP, at most (3P)^k subsets of the catalogue have size ≤ k.
The proof weights each subset by P^(-card) before summing. In particular
there is no extra k^k factor when N grows linearly with k. -/
theorem active_subset_bound {N k P : ℕ} (hp : 1 ≤ P) (hn : k = 0 ∨ N ≤ k * P) :
    (activeSubsets N k).card ≤ (3 * P)^k := by
  rcases hn with rfl | hn
  · have he : activeSubsets N 0 = {∅} := by
      ext s
      simp [activeSubsets]
    simp [he]
  have hp₁ : (1 : ℝ) ≤ P := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < P := lt_of_lt_of_le zero_lt_one hp₁
  have hinv : (P : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp₁
  have hweight : ((activeSubsets N k).card : ℝ) * (P : ℝ)⁻¹ ^ k ≤
      (1 + (P : ℝ)⁻¹)^N := by
    calc
      _ = ∑ _ ∈ activeSubsets N k, (P : ℝ)⁻¹ ^ k := by simp
      _ ≤ ∑ s ∈ activeSubsets N k, (P : ℝ)⁻¹ ^ s.card :=
        sum_le_sum fun s hs => pow_le_pow_of_le_one (by positivity) hinv (mem_filter.mp hs).2
      _ ≤ ∑ s ∈ (univ : Finset (Fin N)).powerset, (P : ℝ)⁻¹ ^ s.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by
        simpa only [prod_const, card_univ, Fintype.card_fin] using
          (prod_one_add (f := fun _ : Fin N => (P : ℝ)⁻¹) univ).symm
  have hpow : (1 + (P : ℝ)⁻¹)^N ≤ (3 : ℝ)^k := by
    have hexp : (N : ℝ) * (P : ℝ)⁻¹ ≤ (k : ℝ) :=
      (mul_inv_le_iff₀ hp₀).mpr (by exact_mod_cast hn)
    calc
      _ ≤ (Real.exp ((P : ℝ)⁻¹))^N :=
        pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp ((N : ℝ) * (P : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (k : ℝ) := Real.exp_monotone hexp
      _ = (Real.exp 1)^k := (Real.exp_one_pow _).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  rw [inv_pow] at hweight
  have h := (mul_inv_le_iff₀ (pow_pos hp₀ k)).mp (hweight.trans hpow)
  rw [mul_pow]
  exact_mod_cast h

/-- A code for one active set, given the selected input rows. There are
G choices of sign data per position, M additional distinguished-only
constraints and N other possible constraints. -/
abbrev ActiveLabel (M N G E J : ℕ) :=
  (Fin J → Fin G) × ↥(activeSubsets M E) × ↥(activeSubsets N J)

theorem active_label_bound {M N G E J P : ℕ} (hp : 1 ≤ P) (hn : N ≤ J * P) :
    Fintype.card (ActiveLabel M N G E J) ≤
      G^J * ((3 * (M + 1))^E * (3 * P)^J) := by
  have hm : E = 0 ∨ M ≤ E * (M + 1) := by
    by_cases he : E = 0
    · exact Or.inl he
    · exact Or.inr ((Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)))
  simp only [ActiveLabel, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (active_subset_bound (Nat.succ_pos _) hm)
    (active_subset_bound hp (Or.inr hn)))



/-- A version of the compression bound with an explicit count for the
active labels. For M and D polynomial in n, G and C absolute constants,
and P polynomial in 1+L, this has the form n^O(E) exp(O(J log(2L))).
The injection hypothesis says that a sign assignment and two subsets of
the deterministic catalogue uniquely identify each system in the family. -/
theorem compressed_of_active_labels {I Ω : Type} [Finite I] [Finite Ω]
    [TopologicalSpace K] [FirstCountableTopology K] [CompactSpace K]
    (T : Inequalities I Ω K) (hd : d ≤ J) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (U : T.closedTests.Point → I → Ω → Prop)
    (upper : ∀ q i z, T.closedTests.pass q i z →
      ((0 : ℝ), q.val) ∈ T.closedTests.tight i z → U q i z)
    (project : (Fin d → ℝ) → Option K) (F : Systems I Ω d E D C)
    (M N G P : ℕ) (hp : 1 ≤ P) (hn : N ≤ J * P)
    (labels : ∀ l s y, s.card ≤ d → Nonempty (Fin (F l s y).size ↪ ActiveLabel M N G E J))
    (active : ∀ (l : ℕ) x, (∃ q, T.closedTests.feasible (1 / ((l : ℝ) + 1)) x q) →
      ∃ s : Finset I, s.card ≤ d ∧ ∃ q, (F l s (fun i => x i.val)).realizes project q ∧
        T.closedTests.witness (1 / ((l : ℝ) + 1)) x s q) :
    Compressed T.closedTests.pass U d
      ((G^J * ((3 * (M + 1))^E * (3 * P)^J)) * (D^E * (3 * C)^(2 * J))) := by
  refine compressed_of_regular_points T hd hD hC U upper project F _ ?_ active
  intro l s y hs
  obtain ⟨e⟩ := labels l s y hs
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin] at h
  exact h.trans (active_label_bound hp hn)

end SmoothedSDP.Multi

