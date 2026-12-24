module

public import KiwiLean.P16a.AlterationFinite
public import KiwiLean.P16a.AlterationRandom
public import KiwiLean.P16a.AlterationCost
public import KiwiLean.P16a.AlterationScale

/-! The lower bound from alteration in the transition range. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Topology Critical
open scoped Nat.Prime

/-- Beyond the balanced pool threshold the deletion argument gives every
constant below the reciprocal of the quadratic transition cost. -/
theorem alteration_branch {t : ℕ → ℕ} {c K : ℝ} (hc : 1/√2 < c) (hc' : c < √2)
    (hk : 0 < K) (hk' : K*(2*√2*c-2*c^2) < 1)
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop,
      let U := log ((n:ℝ)/t n)
      K*(U/log U) ≤ (f (π n+t n) n:ℝ) := by
  obtain ⟨ε,hε,hcost⟩ := alteration_cost hc hc' hk hk' ht hu
  filter_upwards [ht,alteration_scale hε,hcost] with n ht hscale hbudget
  intro U
  obtain ⟨hr,hμ,hrμ,he,hb,hd⟩ := hscale
  obtain ⟨hz,hbt,hx,hs,hcst⟩ := hbudget
  have hn : 0 < n := ht.1.trans ht.2
  obtain ⟨P,X,hP,hX,hprod,hp,hcard,hm⟩ :=
    alteration_pool hn ht.1 hr hμ hrμ he hb hd hbt hx hs
  have h := alteration_lower hP hX hprod ht.1 hp hcard (one_le_exp_iff.mpr hz) hm
    (alteration_sum ht.1 hcst)
  exact (Nat.lt_floor_add_one (K*(U/log U))).le.trans (by exact_mod_cast h)

end KiwiLean.P16a
