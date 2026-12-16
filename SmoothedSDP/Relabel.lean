import SmoothedSDP.PolynomialData
import SmoothedSDP.Compression

/-!
# Returning from the compact enclosure to the original parameter space

The domain at parameter zero consists exactly of the original coordinates.
This identifies the test predicates and transports the compressed lists
without enlarging them.
-/

namespace SmoothedSDP.Multi
open MvPolynomial

theorem Domain.relabel {K I Ω : Type} {d M N E D C B : ℕ} {H : Set (Fin d → ℝ)}
    (A : Domain K d M N E D C) (hh : Set.range A.coord ⊆ H)
    (f : I → Ω → MvPolynomial (Fin d) ℝ) (T U : K → I → Ω → Prop)
    (ht : ∀ q i z, T q i z ↔ eval (A.coord q) (f i z) ≤ 0)
    (hu : ∀ q i z, eval (A.coord q) (f i z) = 0 → U q i z)
    (G : ClosedTests I Ω ↥H)
    (hd : ∀ x : ↥H, ((0 : ℝ), x) ∈ G.domain ↔ ∀ b, eval x.val (A.g b) ≤ 0)
    (hp : ∀ (x : ↥H) i z, ((0 : ℝ), x) ∈ G.test i z ↔ eval x.val (f i z) ≤ 0)
    (he : ∀ (x : ↥H) i z, ((0 : ℝ), x) ∈ G.tight i z → eval x.val (f i z) = 0)
    (hc : Compressed G.pass (fun q i z => ((0 : ℝ), q.val) ∈ G.tight i z) d B) :
    Compressed T U d B := by
  let enc : K → G.Point := fun q =>
    ⟨⟨A.coord q, hh (Set.mem_range_self q)⟩,
      (hd _).mpr ((A.exactDomain _).mp (Set.mem_range_self q))⟩
  have bij : Function.Bijective enc := by
    constructor
    · intro q r h
      exact A.inj (congrArg (fun x : G.Point => x.val.val) h)
    · intro x
      obtain ⟨q, hq⟩ := (A.exactDomain _).mpr ((hd x.val).mp x.property)
      exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  let e := Equiv.ofBijective enc bij
  have coord (x : G.Point) : A.coord (e.symm x) = x.val.val :=
    congrArg (fun y : G.Point => y.val.val) (e.apply_symm_apply x)
  refine hc.relabel e.symm ?_ ?_
  · intro x i z
    rw [ht, coord]
    exact hp x.val i z
  · intro x i z hx
    apply hu
    rw [coord]
    exact he x.val i z hx

end SmoothedSDP.Multi
