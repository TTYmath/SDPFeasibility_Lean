import SmoothedSDP.HighBlock
import SmoothedSDP.HighGroup

/-!
# Integer translation counting by induction on the remaining steps

At each node select one scale, orientation and pair of signed pivot
indices. The selected inputs pay for all the discarded inputs by the
digit gain. Different centers then admit independent recursive choices.
The proof never needs to select a global record length.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Matrix Real Lattice

variable {Ω : Type} {n m d ℓ N : ℕ}
  {S : Finset Ω} {base : Ω → ArrayZ m d} {x : Ω → E m} {y : Ω → E d}
  {L : Submodule ℝ (E m)} {K : Submodule ℝ (E d)} {gain budget : ℝ}

local notation "W" => (2 ^ ℓ : ℕ)
local notation "H" => rootW W
local notation "M" => ((n : ℝ) ^ 20)
local notation "R" => contactRadius n N

private theorem room_rest {t : ℕ} (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 10000 ≤ (W : ℝ)) (ht : t ≤ n ^ 2) :
    (t : ℝ) * (10 * M ^ 2) * ((d : ℝ) + 1) ≤ H := by
  have h := (room_product hn hm hd hw).2
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t:ℝ) ≤ (n:ℝ)^2) (by positivity))
    (by positivity)).trans h

theorem boost_active (hi : Function.Injective base)
    (hn : 3 ≤ n) (hm₀ : 0 < m) (hd₀ : 0 < d) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hw : (n : ℝ) ^ 10000 ≤ (W : ℝ))
    (t : ℕ) (ht : t ≤ n ^ 2) (hl : Available W budget L) (hk : Available W budget K)
    (hpair : PairBounds base S x y R)
    (hx : ∀ u ∈ S, gain ≤ profile W (x u).ofLp R⁻¹)
    (hy : ∀ u ∈ S, gain ≤ profile W (y u).ofLp R⁻¹)
    (ha : budget < gain) (hstop : gain ≤ budget + t * (18 / 100 : ℝ)) :
    Boost base S L K ((t : ℝ) * (10 * M ^ 2) * H ^ 96)
      (2 * (W : ℝ) ^ ((gain - budget) / 2)) := by
  induction t generalizing S L K budget with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero] at hstop; exact (ha.not_ge hstop).elim
  | succ t ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S
      exact ⟨∅,by simp,by simp⟩
    have rp := room_size hn hm₀ hm hw
    have rd := room_size hn hd₀ hd hw
    have hw' := (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
      (by decide : 1000 ≤ 10000)).trans hw
    have hr : 0 < R := pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _
    obtain ⟨T,e,f,q,_,hsub,hq,hg,ho⟩ :=
      select_oriented hne hn hm hd hmN hℓ hw' rp rd hl hk
        (fun u hu => ha.trans_le (hx u hu)) (fun u hu => ha.trans_le (hy u hu))
    let b := budget + logb W q + 18 / 100
    let P := (t : ℝ) * (10 * M ^ 2)
    have hP : 0 ≤ P := by unfold P; positivity
    have hH : 0 < H := by linarith [rp.large]
    have hnext (U : Finset Ω) (hu : U ⊆ S) (L' : Submodule ℝ (E m)) (K' : Submodule ℝ (E d))
        (hl' : Available W b L') (hk' : Available W b K') :
        Boost base U L' K' (P * H ^ 96) ((W : ℝ) ^ ((gain - b) / 2)) := by
      rcases le_or_gt gain b with hb|hb
      · exact Boost.inactive hi hl.1 hb (by positivity) U L' K'
      have hbudget : gain ≤ b + t * (18 / 100 : ℝ) := by
        have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
        rw [Nat.cast_succ] at hstop
        unfold b
        linarith only [hstop,logb_nonneg hl.1 hq₁]
      have h := ih (by omega) hl' hk' (hpair.subset hu)
        (fun u h => hx u (hu h)) (fun u h => hy u (hu h)) hb hbudget
      exact h.mono le_rfl le_rfl le_rfl (le_mul_of_one_le_left (by positivity) one_le_two)
    rw [show ((t+1:ℕ):ℝ) * (10 * M ^ 2) * H ^ 96 =
      10 * M ^ 2 * H ^ 96 + P * H ^ 96 by unfold P; push_cast; ring]
    rcases ho with h|h
    · exact boost_oriented rp rd hl hk (room_product hn hm hd hw).1 hP
        (room_rest hn hm hd hw (by omega : t ≤ n^2)) hr hq hpair hsub hg h hnext
    · have hv := boost_oriented (gain := gain) rd rp hk hl (room_product hn hd hm hw).1 hP
        (room_rest hn hd hm hw (by omega : t ≤ n^2)) hr hq hpair.swap hsub hg h
        (fun U hu K' L' hk' hl' => (hnext U hu L' K' hl' hk').swap)
      simpa only [transpose_neg,transpose_transpose,neg_neg] using hv.swap

/-- The counting estimate on arrays holds with exponent minus half of
the common lower bound for the two profiles. -/
theorem array_density (hi : Function.Injective base)
    (hb : ∀ u i j, 0 ≤ base u i j ∧ base u i j < (W : ℤ))
    (hn : 3 ≤ n) (hm₀ : 0 < m) (hd₀ : 0 < d) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hw : (n : ℝ) ^ 10000 ≤ (W : ℝ))
    (hpair : PairBounds base S x y R)
    (hx : ∀ u ∈ S, gain ≤ profile W (x u).ofLp R⁻¹)
    (hy : ∀ u ∈ S, gain ≤ profile W (y u).ofLp R⁻¹)
    (hpos : 0 < gain) (hsmall : gain ≤ m * (18 / 100 : ℝ)) :
    (S.card : ℝ) / (W : ℝ) ^ (m * d) ≤ (W : ℝ) ^ (-gain / 2) := by
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hw₁ := (one_lt_pow₀ hn₁ (by decide : 10000 ≠ 0)).trans_le hw
  have hu := boost_active hi hn hm₀ hd₀ hm hd hmN hℓ hw m hm
    (Available.start m hw₁) (Available.start d hw₁) hpair hx hy hpos (by rwa [zero_add])
  rw [sub_zero] at hu
  have h₀ := zero_lt_one.trans_le (rootW_pow_two hℓ).1
  have hbound := room_rest hn hm hd hw hm
  refine hu.density_half hb hn hm hd ((pow_le_pow_right₀ hn₁.le
    (by decide : 1000 ≤ 10000)).trans hw) ?_
  rw [show H ^ 97 = H * H ^ 96 by ring]
  exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hbound) (by positivity)

end SmoothedSDP.Translation
