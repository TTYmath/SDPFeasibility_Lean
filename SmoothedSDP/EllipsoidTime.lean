import SmoothedSDP.EllipsoidRun
import SmoothedSDP.EllipsoidBudget
import SmoothedSDP.EllipsoidProgram

/-!
# Uniform time for a sequence of central cuts

Keep the input word alongside the state. Every call to the program for
the normal uses only that word and the current rational center.
-/
noncomputable section
namespace SmoothedSDP.Ellipsoid
open Uniform Tape

variable {α : Type} {c : Ctx α} {K : α → Type}
  [∀ a, Code (K a)] [∀ a, Fintype (K a)] [∀ a, DecidableEq (K a)]
  [∀ a, Nonempty (K a)]
  {x : α → W} {g : ∀ a, (K a → ℚ) → K a → ℚ} {b t : α → ℕ}

/-- The normal is computable from the encoded data and any query. The
complexity is uniform over all queries, including ones outside the ball. -/
def Oracle (x : α → W) (g : ∀ a, (K a → ℚ) → K a → ℚ) : Prop :=
  ∀ {β : Type} {d : Ctx β} (r : β → α), Fast d (fun i => x (r i)) →
    ∀ v : ∀ i, K (r i) → ℚ, ReadyVector d v →
      ReadyVector d (fun i => g (r i) (v i))

variable [Basic] [Closure] [ReadOps] [NatOps]

omit [∀ a, Nonempty (K a)] [∀ a, DecidableEq (K a)] in
theorem next_record (hg : Oracle x g) (s : ∀ a, State (K a))
    (h : Fast c (fun a => record (x a) (b a) (s a))) :
    Fast c (fun a => record (x a) (b a) (update (b a) (s a) (g a (s a).z))) := by
  unfold record at h ⊢
  have hb : N c b := h.second.first
  have hz : ReadyVector c (fun a => (s a).z) := h.second.second.first
  have hA : ReadyMatrix c (fun a => (s a).A) := h.second.second.second
  have ho := hg id h.first _ hz
  obtain ⟨hy,hB⟩ := update_ready (s := s) hb hz hA ho
  exact h.first.pair (hb.pair (hy.pair hB))

omit [∀ a, Nonempty (K a)] [∀ a, DecidableEq (K a)] [∀ a, Fintype (K a)]
    [Basic] [Closure] [NatOps] [ReadOps] in
theorem Oracle.comp (hg : Oracle x g) {β : Type} (r : β → α) :
    Oracle (fun i => x (r i)) (fun i => g (r i)) := by
  intro γ d f hf v hv
  exact hg (r ∘ f) hf v hv

theorem center_ready (hx : Fast c x) (hb : N c b) (he : Enum c K) (hg : Oracle x g)
    (ht : N c t) (hl : ∀ a, t a ≤ steps (Fintype.card (K a)) (b a)) :
    ReadyVector c (fun a => (run (b a) (g a) (t a)).z) := by
  let F (a : α) (i : ℕ) := record (x a) (b a) (run (b a) (g a) i)
  obtain ⟨hz,hA⟩ := initial_ready hb he
  have hf : Fast c (fun a => F a 0) := hx.pair (hb.pair (hz.pair hA))
  have hn := he.count.poly
  have hN := ((hx.length.add hb.poly).add hn).add he.length
  have hstep : Fast (Words.context (fun p : α × ℕ => F p.1 p.2))
      (fun p => F p.1 (p.2+1)) :=
    next_record (b := fun p : α × ℕ => b p.1) (hg.comp Prod.fst)
      (fun p : α × ℕ => run (b p.1) (g p.1) p.2) (Fast.input _)
  have hs : Fast c (fun a => F a (t a)) := by
    refine Fast.iterate F ht hf hstep (budget_poly hN) ?_
    intro a i hi
    have hi' := hi.trans (hl a)
    refine record_length (by omega) (by omega) (by omega) ?_ hi' (run_bounds _ hi')
    intro j
    have hkey := member_length (xs := (elems (K a)).map word)
      (List.mem_map.mpr ⟨j,Code.mem _,rfl⟩)
    omega
  exact hs.second.second.first

end SmoothedSDP.Ellipsoid
