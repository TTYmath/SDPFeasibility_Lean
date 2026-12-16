import SmoothedSDP.VectorSchur
import SmoothedSDP.XFresh

/-!
# The first conditional probability for a vector record

The second draw disappears on the projected subspace. The leading
principal block is fixed by the conditioning, so the Schur tests use
only one fresh row each. Their compact parameters may depend on the
whole observation.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Contact Scales VTest

variable {n m e N ℓ : ℕ} [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
  {A₀ : Matrix (Fin n) (Fin n) ℝ} {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian}
  {b : Fin m → ℝ} {dual : Bool}

theorem vector_first (w : Contacts hA h₀ b dual N ℓ)
    (Q : Matrix (Fin e) (Fin m) ℤ) (B : Matrix (Fin m) (Fin (m - e)) ℤ)
    (ξ : ℝ) (s u : ℕ) (k : XShape n m)
    (hB : KernelBasis ((2 : ℝ) ^ ℓ) Q B) (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hs : n ^ 100 ≤ s)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hβ : 0 ≤ beta ((2 : ℝ) ^ ℓ) (false, s, e, u))
    (hle : beta ((2 : ℝ) ^ ℓ) (false, s, e, u) ≤ m) (V₀ : FirstDraw n m (2 ^ ℓ)) :
    Grid.prob (vectorFirstEvent (badGrid hA h₀ b dual N ℓ) (xRecord w Q ξ s u k) B k.loc V₀) ≤
      k.rateV e ((2 : ℝ) ^ ℓ) (beta ((2 : ℝ) ^ ℓ) (false, s, e, u)) := by
  letI : Nonempty (Digit m (2 ^ ℓ)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  let M := fixed k N s Q A A₀ V₀
  refine M.probability hn hm hmn hnN hs hW (pow_le_pow_right₀ one_le_two hℓ) hβ hle _ ?_
  rintro Z ⟨P,hP⟩
  obtain ⟨U,hr,_,hpen⟩ := hP.pencil A hB
  obtain ⟨hc,x₀,hp,_,hz⟩ := hr
  obtain ⟨θ,hx,ht⟩ := exists_vectorX hp.mem (w U).t
  have he : xStar N s (perturbed A U.val) A₀ x₀ (w U).t =
      starAt N s Q A A₀ (blockFill k.loc V₀ Z) θ := by
    rw [starAt, hx, ht, xStar, xStar, hpen x₀ hp.mem]
  dsimp only at hz
  rw [he] at hz
  obtain ⟨hb,_,τ,⟨T⟩,hf⟩ := hz
  refine ⟨θ, ?_, ⟨(fun p => T.C (k.σ p.val.val.2) p.val.val.1), actual_bound T hf hb, ?_⟩, ?_⟩
  · rw [M.eval_den, show M = fixed k N s Q A A₀ V₀ from rfl, fixed_eval,
      ← submatrix_eq k N s Q A A₀ V₀ Z θ]
    exact pivot_det_ne_zero T.pd (lead k).injective
  · intro a
    have heq := residual_eq k N s Q A A₀ V₀ Z θ
      (fun p => T.C (k.σ p.val.val.2) p.val.val.1) a
    exact (congrArg abs heq).trans_le (actual_gram T hf (levels_pos m) le_rfl (pos k a))
  · intro i hi hiL c
    change Grid.prob (fun z : Digit m (2 ^ ℓ) =>
      |(∑ j, ((z j).val : ℝ) * vectorX Q θ j) - c| ≤ 4 * xFirstRadius N s m i) ≤ _
    rw [hx]
    exact hc.fresh_first hp hn (by omega) hmn hnN hmN hℓ hW hi hiL c

end SmoothedSDP.Lattice
