module
public import KiwiLean.P16a.QuantileSplit
public import KiwiLean.P16a.QuantileOne
public import KiwiLean.P16a.QuantileMany
public import KiwiLean.P16a.QuantileDensity
public import KiwiLean.P16a.QuantileSizes

/-! The three cases in the quantile upper bound. In the intermediate
case we can record just two large primes and use all others as part
of the cofactor. No restrictions on prime multiplicities are needed. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime Classical

theorem quantile_upper {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ, log (log n)/2 ≤ (r:ℝ) → (r:ℝ) ≤ C*log (log n) →
      (omegaTail n (r+1)).card < t →
      (n:ℝ)/(log n)^D ≤ (#{x ∈ Icc 1 n | x.primeFactors.card = r+1}:ℝ) →
      f (π n+t) n ≤ r+1+Nat.clog 2 (4*r) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hL.eventually_ge_atTop 1,eventually_gt_atTop 0,quantile_one
    (show 0 < C+1 by positivity) hD,quantile_sizes hC,quantile_density hD,eventually_good hD]
    with n hl hn ho hs hd hb r t hr hr' htail hlayer
  change 1 ≤ log n at hl
  have hp : 0 < log n := by linarith
  let d := Nat.clog 2 (4*r)
  let R := r+1+d
  let s := Nat.sqrt R + 1
  obtain ⟨hd₂,hdb,hsb,hR,hdj,hsj,hpow,hsq,hcost⟩ := hs r hr hr'
  have hj : ((2:ℕ):ℝ) ≤ log (log n) := (Nat.cast_le.mpr hd₂).trans hdj
  have hdiv : (n:ℝ)/(log n)^D/4 = n/(4*(log n)^D) := by ring
  apply f_le
  intro A hA ha
  obtain ⟨B,hba,hgood,hcase⟩ := quantile_split (d := d) (by positivity) hA ha htail hlayer
    (by convert hb using 1; ring)
  have hB := hba.trans hA
  suffices hw : Witness B R by
    obtain ⟨P,hP,hpr,hc⟩ := hw
    exact ⟨P,hP,hpr,hc.trans_le (card_le_card (supported_mono hba (Subset.refl P)))⟩
  rcases hcase with ⟨hcard,hsmall⟩|⟨hcard,hmid⟩|⟨hcard,hbig⟩
  · rw [hdiv] at hcard
    obtain ⟨P,hP,hpr,hc⟩ := ho R (hr.trans (Nat.cast_le.mpr (by unfold R; omega))) hR
      B hB hcard (fun x hx => ⟨(hgood x hx).1,hsmall x hx⟩)
    obtain ⟨Q,hpq,hQ,hq⟩ := pad_primes hpr hP
    exact ⟨Q,hQ,hq,hc.trans_le (card_le_card (supported_mono (Subset.refl B) hpq))⟩
  · rw [hdiv] at hcard
    obtain ⟨h₁,h₂⟩ := hd 2 s hj hsj hsq
    refine quantile_many hl hB (exp_pos _) (exp_pos _) (fun x hx => (hmid x hx).1)
      (Nat.succ_pos _) hsb ?_ (h₁.trans hcard) h₂
    exact fun x hx => hcost _ ((good_card (hgood x hx).1).trans
      (add_le_add_right (Nat.cast_le.mpr (hmid x hx).2.le) _))
  · rw [hdiv] at hcard
    obtain ⟨h₁,h₂⟩ := hd d 2 hdj hj hpow
    refine quantile_many hl hB (exp_pos _) (exp_pos _) hbig (by decide : 1 ≤ 2)
      hdb ?_ (h₁.trans hcard) h₂
    intro x hx
    simpa [R] using (hgood x hx).2

end KiwiLean.P16a
