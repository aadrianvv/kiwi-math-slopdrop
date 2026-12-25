import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

/-! # Oscillation cannot hide in tolerance-dependent macroscopic radii
For each multiplicative tolerance one may use a different *fixed*
dilation and normalization. No uniformity of thresholds or lower
bound on those dilations is needed. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Real Filter
open scoped Topology

theorem calibrated_limit {g : ℝ → ℝ} {a U : ℝ} (ap : 0 < a)
    (low : ∀ᶠ R in atTop, a ≤ g R) (high : ∀ᶠ R in atTop, g R ≤ U)
    (bounds : ∀ D : ℝ, 1 < D → D ≤ 2 →
      ∃ (ρ s : ℝ), 0 < ρ ∧ 0 < s ∧
        ∀ᶠ n : ℝ in atTop, ∀ᶠ m : ℝ in atTop, g (ρ*n)/s ≤ D*(g (ρ*m)/s)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto g atTop (𝓝 c) := by
  let c := liminf g atTop
  have bounded := isBoundedUnder_of_eventually_le high
  have lower : a ≤ c := le_liminf_of_le bounded.isCoboundedUnder_ge low
  have cp := ap.trans_le lower
  refine ⟨c,cp,tendsto_order.mpr ⟨fun _ h =>
    eventually_lt_of_lt_liminf h (isBoundedUnder_of_eventually_ge low),?_⟩⟩
  intro b cb
  have one := (one_lt_div cp).mpr cb
  obtain ⟨D,d1,drest⟩ := exists_between (lt_min (by norm_num : (1:ℝ) < 2) one)
  obtain ⟨d2,db⟩ := lt_min_iff.mp drest
  obtain ⟨ρ,s,rp,sp,step⟩ := bounds D d1 d2.le
  have dilation : Tendsto (fun r : ℝ => r/ρ) atTop atTop :=
    tendsto_id.atTop_div_const rp
  filter_upwards [dilation.eventually step] with R hn
  have flat : ∀ᶠ S : ℝ in atTop, g R ≤ D*g S := by
    filter_upwards [dilation.eventually hn] with S hs
    simp only [mul_div_cancel₀ _ rp.ne'] at hs
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right sp] at hs
    exact hs
  have dp := zero_lt_one.trans d1
  have lim : g R/D ≤ c := le_liminf_of_le bounded.isCoboundedUnder_ge
    (flat.mono fun S hh => (div_le_iff₀ dp).mpr (by rwa [mul_comm]))
  exact ((div_le_iff₀ dp).mp lim).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ cp).mp db)

#print axioms calibrated_limit
end KiwiLean.R404.RingTransfer
