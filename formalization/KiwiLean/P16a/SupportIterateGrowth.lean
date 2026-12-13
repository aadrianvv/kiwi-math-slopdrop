module

public import KiwiLean.P16a.SupportIterate
public import KiwiLean.P16a.PrimesScale

/-! Polynomial scale conditions for the two ways of padding a witness. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter
open scoped Nat.Prime

variable {Y L R D' k : ℕ → ℕ} {a b c d : ℝ}

/-- The auxiliary step may require any sublinear power of excess. If we
cannot pad by large primes then even after R removals that much excess
remains above the number of used primes exceeding the square root. -/
theorem eventually_padding_budget (hY : Growth Y a) (hR : Growth R c)
    (hD : Growth D' d) (ha : 0 < a) (hc : c < 1) (hd : d < 1) :
    ∀ᶠ n in atTop, π (n / Y n) + 2 * R n + D' n ≤ π n := by
  obtain ⟨e, he, he'⟩ := exists_between (max_lt zero_lt_one (show 1-a < 1 by linarith))
  obtain ⟨he₀,he₁⟩ := max_lt_iff.mp he
  have hw := Growth.floor he₀
  have hu := Growth.id.lt (hw.mul hY) (by linarith)
  have hg := (hw.add ((Growth.const (by decide : 0 < 2)).mul hR)).add hD
  have hbudget := hg.lt_primeCounting Growth.id zero_lt_one
    (max_lt (max_lt he' (by rwa [zero_add])) hd)
  filter_upwards [hY.pos,hu,hbudget] with n hy hn hh
  have hn' : n / Y n ≤ ⌊(n:ℝ)^e⌋₊ := (Nat.div_le_iff_le_mul hy).mpr (by omega)
  have hp : π (n / Y n) ≤ n / Y n := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
    simpa only [Nat.card_Ioc, Nat.sub_zero] using
      card_filter_le (Ioc 0 (n / Y n)) Nat.Prime
  omega

/-- It suffices to find a small witness with the indicated surplus at the
target density and a shorter witness of any positive surplus at the
auxiliary density. The number of primes R(n) is fixed across all families. -/
theorem eventually_forces_dichotomy (hY : Growth Y a) (hL : Growth L b)
    (hR : Growth R c) (hD : Growth D' d) (ha : 0 < a) (ha' : a < 1/2)
    (hb : 2*b < c) (hc : c < 1) (hd : d < 1) (hk : ∀ᶠ n in atTop, π n ≤ k n)
    (hsmall : ∀ᶠ n in atTop, ∀ A ⊆ Icc 1 n, A.card = k n →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π (Y n) < X.card ∧ X.card ≤ R n)
    (hstep : ∀ᶠ n in atTop, ∀ B ⊆ Icc 1 n,
      (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + D' n ≤ B.card →
      ∃ X ⊆ B, X.card ≤ L n ∧ (X.biUnion Nat.primeFactors).card < X.card) :
    ∀ᶠ n in atTop, Forces (k n) n (R n) := by
  have hL' := (hL.pow 2).lt hR (by norm_num; linarith)
  filter_upwards [hY.pos,hY.lt Growth.natSqrt ha',hL',hk,
    eventually_padding_budget hY hR hD ha hc hd,hsmall,hstep] with n hy hs hl hkn hbudget h₁ h₂
  exact forces_dichotomy hy hs.le hl.le (hbudget.trans hkn) h₁ h₂

end KiwiLean.P16a
