module

public import KiwiLean.P16a.Chain
public import KiwiLean.P16a.Exponent
public import KiwiLean.P16a.Pool
public import KiwiLean.P16a.PoolChoose
public import KiwiLean.P16a.PrimesScale
public import KiwiLean.P16a.Random

/-! Polynomial asymptotics of the chain construction in the intermediate
range of the prime-support problem. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter
open scoped Nat.Prime

private lemma chain_from_counts {t N m L l U W n : ℕ}
    (ht : 0 < t) (hm : m = N + t) (hN : N ≤ π U) (h₄ : 4 ≤ N)
    (hc : m ≤ N.choose 4) (hs : 32 * m * L ^ 2 ≤ N ^ 3)
    (hW : N + 2 * m ≤ π W) (hS : N + m * (l + 2) ≤ π (Nat.sqrt n))
    (hw : W ≤ Nat.sqrt n) (hn : U ^ 2 * W ≤ n) :
    L * (l + 2) ≤ f (π n + t) n := by
  obtain ⟨P, hp, hcard⟩ := exists_prime_pool hN
  subst N
  obtain ⟨A, _, ha, h₁, h₂⟩ := exists_sparse (by decide : 3 ≤ 4) h₄ hc hs
  obtain ⟨b, hi, h₃, h₅⟩ := supply_private_primes hW hS hw
  exact chain_lower ht hm hp ha h₁ h₂ hi h₃ h₅ hn

/-- Sufficient inequalities for the exponents of the pool size, pool cutoff,
endpoint cutoff, number of internal primes and sparsity range respectively. -/
private theorem chain_rates {t : ℕ → ℕ} {θ b α β γ u v : ℝ} (ht : Growth t θ)
    (hb : 0 < b) (hα : 0 < α) (hβ : α < β) (hαθ : α < θ)
    (hγ : θ < γ) (hγ' : γ < 1 / 2) (hu : 0 < u) (hv : 0 < v)
    (hpath : θ + u < 1 / 2) (hendpoint : 2 * β + γ < 1)
    (hsparse : θ + 2 * v < 3 * α)
    (hcost : b < v + u) :
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ b⌋₊ < f (π n + t n) n := by
  have hN := Growth.floor hα
  have hU := Growth.floor (hα.trans hβ)
  have hW := Growth.floor ((hα.trans hαθ).trans hγ)
  have hm := hN.add ht
  rw [max_eq_right hαθ.le] at hm
  have hL := Growth.floor hv
  have htwo := Growth.const (by decide : 0 < 2)
  have hl := (Growth.floor hu).add htwo
  rw [max_eq_left hu.le] at hl
  have hpool := hN.lt_primeCounting hU (hα.trans hβ) hβ
  have hfour := (Growth.const (by decide : 0 < 4)).lt hN hα
  have hc := hm.eventually_le_choose hN (r := 4) hα (by norm_num; linarith only [hsparse, hv, hα])
  have hs := hm.eventually_sparse_size hL hN (by decide : 3 ≤ 4) (by norm_num; linarith)
  have hend := (hN.add (htwo.mul hm)).lt_primeCounting hW ((hα.trans hαθ).trans hγ)
    (max_lt (hαθ.trans hγ) (by linarith))
  have hfull := (hN.add (hm.mul hl)).lt_primeCounting Growth.natSqrt (by norm_num)
    (max_lt (by linarith) hpath)
  have hw := hW.lt Growth.natSqrt hγ'
  have hn := ((hU.pow 2).mul hW).lt Growth.id (by norm_num; linarith)
  have hgoal := (Growth.floor hb).lt (hL.mul hl) hcost
  filter_upwards [ht.pos, hpool, hfour, hc, hs, hend, hfull, hw, hn, hgoal]
    with n ht' hp h₄ hc' hs' hend' hfull' hw' hn' hg
  exact hg.trans_le (chain_from_counts ht' rfl hp.le h₄.le hc' hs' hend'.le hfull'.le hw'.le hn'.le)

/-- Every exponent below the chain exponent is an eventual lower bound.
The displacement δ leaves room for the prime counts and the first moment.
The two factors in the resulting support size lose a total of 5δ. -/
theorem eventually_chain_lower {t : ℕ → ℕ} {θ b : ℝ} (ht : Growth t θ)
    (ha : 1 / 3 < θ) (hz : θ < 1 / 2) (hb : 0 < b) (hb' : b < chain θ) :
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ b⌋₊ < f (π n + t n) n := by
  obtain ⟨δ, hδ, he⟩ := exists_between (lt_min (sub_pos.mpr hz)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 100) (div_pos (sub_pos.mpr hb') (by norm_num : (0 : ℝ) < 5))))
  obtain ⟨h₁, he'⟩ := lt_min_iff.mp he
  obtain ⟨h₂, h₃⟩ := lt_min_iff.mp he'
  unfold chain at h₃
  apply chain_rates (α := (1 - θ) / 2 - 2 * δ) (β := (1 - θ) / 2 - δ)
    (γ := θ + δ) (u := 1 / 2 - θ - δ) (v := (3 - 5 * θ) / 4 - 4 * δ) ht hb
  all_goals linarith

end KiwiLean.P16a
