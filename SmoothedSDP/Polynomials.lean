import SmoothedSDP.Optimizer
import SmoothedSDP.Coefficients
import SmoothedSDP.Relabel

/-!
# Deterministic compression for polynomial inequalities

The finite catalogue of real coefficients fits in a countable base
field. All subsequent generic choices are fixed before choosing row data.
There is no genericity assumption on the original input polynomials.
-/

noncomputable section
namespace SmoothedSDP.Multi
open MvPolynomial SmoothedSDP.Roots

theorem polynomial_compression : PolynomialCompression := by
  classical
  intro K I Ω _ _ d M N E D C J P A hA hd hp hn hD f hf T U ht hu
  obtain ⟨H, hc, hh⟩ := hA
  let p : Tags M N (I × Ω) → MvPolynomial (Fin d) ℝ :=
    Sum.elim A.g (fun iz => f iz.1 iz.2)
  have hdeg (i) : degreeBound A.S D C (p i) := by
    rcases i with i | ⟨i, v⟩
    · exact A.degree i
    · exact hf i v
  obtain ⟨F, hF, g, hmap, hsupp⟩ := lower_coefficients p
  have hsys := system_lower_coefficients hmap
  obtain ⟨z, hz, hunit⟩ := generic_unit F (Fin d ⊕ Tags M N I)
  let B : Catalogue F I Ω d M N E D C :=
    { S := A.S
      size := A.size
      p := g
      deg := fun i b hb => hdeg i b (by rw [← hsupp]; exact hb)
      dep := fun i x y h => by rw [hsys]; exact A.depends i x y h
      z := z
      independent := hz
      unit := hunit }
  have hg (x : Fin d → ℝ) (b) : system F B.p x (.inl b) = eval x (A.g b) := by
    change system F g x (.inl b) = _
    rw [hsys]
    rfl
  have hrow (x : Fin d → ℝ) (i v) :
      system F B.p x (.inr (i,v)) = eval x (f i v) := by
    change system F g x (.inr (i,v)) = _
    rw [hsys]
    rfl
  have hsub : Set.range A.coord ⊆ H :=
    fun x hx => hh x fun b => ((A.exactDomain x).mp hx b).trans zero_le_one
  have hbox : B.contains H := by
    intro x hx
    apply hh
    intro b
    rw [← hg]
    exact hx b
  refine A.relabel hsub f T U ht hu (B.tests H).closedTests ?_ ?_ ?_
    (B.compressed H hc hbox hd hp hn hD)
  · intro x
    change (∀ b, system F B.p x.val (.inl b) ≤ (0:ℝ) * B.z (.inr (.inl b))) ↔ _
    simp only [zero_mul, hg]
  · intro x i v
    change (∃ _ : Unit, ∀ _ : Unit,
      system F B.p x.val (.inr (i,v)) ≤ (0:ℝ) * B.z (.inr (.inr i))) ↔ _
    simp [hrow]
  · rintro x i v ⟨_, _, _, h⟩
    change system F B.p x.val (.inr (i,v)) = (0:ℝ) * B.z (.inr (.inr i)) at h
    rwa [zero_mul, hrow] at h

end SmoothedSDP.Multi
