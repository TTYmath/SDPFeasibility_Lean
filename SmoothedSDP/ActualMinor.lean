import SmoothedSDP.ColumnHit
import SmoothedSDP.ColumnMove
import SmoothedSDP.ModelConstruction

/-!
# Lemma 10 for a fixed minor of the second draw

Condition on every column outside the minor. These columns determine
the coefficients of one rational family, common to all outcomes of the
remaining independent columns. The fitted parameters need not be fixed.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Multi Scales

variable {n m e N s u ℓ K : ℕ} {k : BandShape n m} {β : ℝ}

/-- Use the same box for every successful observation of the selected
columns, then apply the independent row bound. -/
theorem ColumnModel.hit_bound (M : ColumnModel k e) (a : Fin K → Positions k)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N)
    (hs : n ^ 100 ≤ s) (hℓ : ℓ ≤ N) (he : e ≤ n ^ 2)
    (hK₁ : 1 ≤ K) (hK : K ≤ k.total) (hJ : k.total ≤ K + e)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hβ : 0 ≤ β) (hle : β ≤ m) :
    Grid.prob (M.Hit (ℓ := ℓ) N s β a) ≤ k.secondRate e (reverseCost 8) ((2 : ℝ) ^ ℓ) β := by
  obtain ⟨h,hfit⟩ := M.compact_hits N s β a ℓ
  have hmove := M.move h a hn (by omega) hmn hnN hs hℓ
  refine le_trans ?_ (M.stages_bound N s ℓ h a hn hm hmn hs he hK₁ hK hJ hW hβ hle hmove)
  apply Grid.prob_mono
  intro y hy
  obtain ⟨p,hobs,hfresh⟩ := hfit y hy
  have heq : ∃ p' : M.Params N s h (levels m - levels m), ∀ j (z : ColSample m ℓ),
      M.row N s h (a j) p' z = M.row N s h (a j) p z := by
    rw [Nat.sub_self]
    exact ⟨p,fun _ _ => rfl⟩
  obtain ⟨p',hp⟩ := heq
  refine ⟨p',?_,?_⟩
  · intro j
    simp only [ColumnModel.tests,hp,Nat.sub_self]
    exact hobs j
  intro j i hi hiL
  have hb : levels m - i < levels m := by omega
  simp only [ColumnModel.tests,hp,reversePsi, if_pos hb]
  have hmass := hfresh _ hb j
  rw [← mass_uniform] at hmass
  exact hmass

/-- The probability of (47) for one minor. There is no assumption on the
fixed entries, the first draw or the completion matrix in this estimate. -/
theorem pivot_event_bound (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : BandShape n m) (z : MatrixRecord n e)
    (B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ)
    (T : Matrix (Fin (triangleDim n)) (ColIndex n e) ℝ) (V : FirstDraw n m (2 ^ ℓ))
    (f : Positions k ↪ ColIndex n e)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N)
    (hs : n ^ 100 ≤ s) (hℓ : ℓ ≤ N) (he : e ≤ m) (hj : m < k.total)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hβ : 0 ≤ beta ((2 : ℝ) ^ ℓ) (true, s, e, u))
    (hle : beta ((2 : ℝ) ^ ℓ) (true, s, e, u) ≤ m) :
    Grid.prob (PivotEvent A₀ A N s u k z B T V f) ≤
      k.secondRate e (reverseCost 8) ((2 : ℝ) ^ ℓ) (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) := by
  have hc : Fintype.card (Positions k) = k.total := card_Core (k.bounded _)
  have hJ := card_le_selectedCols_add f
  have hK := card_selectedCols_le f
  rw [hc] at hJ hK
  have hK₁ : 1 ≤ (selectedCols f).card := by omega
  choose M hM using fun P₀ => construct_model (N := N) (s := s) A₀ A k z B T V f P₀
  refine condition_columns (selectedCols f) _
    (fun P₀ => (M P₀).Hit N s (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (selPos f))
    (fun P₀ => (M P₀).hit_bound (selPos f) hn hm hmn hnN hs hℓ (he.trans hmn)
      hK₁ hK hJ hW hβ hle) ?_
  intro P hp P₀ hagree
  obtain ⟨v₀, hv, _, hpd, _, L, hfac, hd, hu, _, hD, x, t, η, hx, ht, hη, hr, hf⟩ := hp
  obtain ⟨θ,hθ⟩ := (mem_realRowSpace _ _).mp hv
  subst v₀
  obtain ⟨hne,hinv,hoff⟩ := hM P₀ θ L hpd hfac hd hu hD.nonzero
  have heq := hoff x t
  rw [← minorCenter_congr A₀ A k B V f hagree] at heq
  exact ColumnModel.hit_of_post (P := P) (f := f) hne hinv heq hD hx ht hη hr hf

end SmoothedSDP.Lattice
