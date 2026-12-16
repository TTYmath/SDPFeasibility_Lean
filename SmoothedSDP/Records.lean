import SmoothedSDP.Rates

/-!
# Probability bounds for the two parameter tables

These theorems use Lemma 10 twice at fixed discrete choices. The tests
may be different for every realization of the first block. Constructing
the tests from SDP data, proving their rates and counting the records
are separate obligations.
-/

noncomputable section
namespace SmoothedSDP.Multi.Test
open Finset Savings

variable {n b m e E E' H L K J : ℕ} {W β : ℝ} {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

/-- The parameter table preceding (31), with stage counts h in the
forward order. The second test traverses the counts in reverse. -/
theorem x_record (A : Test Ω H L n b E W)
    (B : (Fin H → Ω) → Test Ψ (m - e) L n b E' W)
    (h : ℕ → ℕ) (ψ : ℕ → ℝ)
    (hh : Antitone h) (hle : ∀ i < L, h i ≤ H)
    (hφ : Monotone A.α) (hψ : Antitone ψ) (hL : ψ L = 0)
    (pay : ∀ i ≤ L, β + 3 / 100 ≤ A.α i + ψ i)
    (hφmax : A.α L ≤ β + 1) (hψmax : ψ 0 ≤ β + 1)
    (ha : ∀ i < L, A.d (i + 1) = H - h i + e + 1)
    (hb : ∀ x, A.event x → ∀ i < L, (B x).d (i + 1) = h (L - 1 - i) + e + 2)
    (hr : ∀ x, A.event x → ∀ i ≤ L, (B x).α i = ψ (L - i)) :
    A.both B ≤ overhead n b E H L * overhead n b E' (m - e) L *
      W ^ (-((m : ℝ) * (β + 3 / 100) - (3 * (e : ℝ) + 3) * (β + 1))) := by
  apply combine
  intro x hx
  have heq : A.saving = forward L A.α (fun i => h i - e - 1) := by
    unfold saving forward
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hcount : H - A.d (i + 1) = h i - e - 1 := by
      rw [ha i hi']
      have := hle i hi'
      omega
    dsimp only
    rw [hcount]
  have hb' : (B x).saving = backward L ψ (fun i => m - h i - 2 * e - 2) := by
    apply reverse _ _ _ (hr x hx)
    intro i hi
    rw [hb x hx i hi]
    omega
  rw [heq, hb']
  exact x_bound hh hφ hψ A.start hL pay hφmax hψmax

/-- The first test on the Y side uses a single precision. The second
has K selected columns, and its unexposed bands cost J − Nᵢ parameters.
The conclusion is before multiplication by the label count. -/
theorem y_record (A : Test Ω m 1 n b E W)
    (B : (Fin m → Ω) → Test Ψ K L n b E' W)
    (N j : ℕ → ℕ) (ψ : ℕ → ℝ)
    (hψ : Antitone ψ) (hL : ψ L = 0) (hψmax : ψ 0 ≤ β + 1)
    (hK : J ≤ K + e) (hN : ∀ i < L, N i ≤ J)
    (hcore : ∀ i < L, ∑ l ∈ range (i + 1), j l = N i - m)
    (ha : A.d 1 = e + 1) (ha' : β + 4 / 100 ≤ A.α 1)
    (hb : ∀ x, A.event x → ∀ i < L, (B x).d (i + 1) = m + 1 + e + (J - N (L - 1 - i)))
    (hr : ∀ x, A.event x → ∀ i ≤ L, (B x).α i = ψ (L - i)) :
    A.both B ≤ overhead n b E m 1 * overhead n b E' K L *
      W ^ (-(((m - e - 1 : ℕ) : ℝ) * (β + 4 / 100) +
        ((∑ i ∈ range L, (j i : ℝ) * ψ i) - (2 * (e : ℝ) + 1) * (β + 1)))) := by
  apply combine
  intro x hx
  have hb' : (B x).saving = backward L ψ (fun i => K - (m + 1 + e) - (J - N i)) := by
    apply reverse _ _ _ (hr x hx)
    intro i hi
    rw [hb x hx i hi]
    omega
  rw [hb']
  refine add_le_add ?_ (y_bound hψ hL hψmax hK hN hcore)
  simp only [saving, forward, sum_range_one, zero_add, A.start, sub_zero, ha, Nat.sub_sub]
  rw [mul_comm (A.α 1)]
  exact mul_le_mul_of_nonneg_left ha' (by positivity)

end SmoothedSDP.Multi.Test
