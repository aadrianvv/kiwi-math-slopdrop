import KiwiLean.R404.NolinCriticalStrips
import KiwiLean.R404.NolinMarkerFromFour
import KiwiLean.R404.UpperProduct
import KiwiLean.R404.Dec23TwoSignSixWindow

/-! # The finite-arm inputs for the near-critical profile

Critical paper limits and the one landed-arm lower comparison suffice
for the strip, one-arm, minority and product estimates. The comparison
is required at one absolute threshold only. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set Filter Clock KiwiLean.R398.Arm ArmMenger
open scoped Topology

theorem profile_inputs_from_critical_arms :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε c d : ℝ}, 0 < ε → ε ≤ e → 0 < c → 0 < d →
    Sharp (fun R => Clock.weight (Clock.diskExit R)) c →
    Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 d) →
    CriticalPaperLimits centerDisk → Nolin.LandedLowerComparison ε →
    (∀ t : ℝ, 0 < t → t < 1/2 → ∃ q g γ : ℝ, PublishedStrips t q g γ) ∧
    (∃ G : ℝ, 0 < G ∧ ∀ (ρ : ℝ) (free : Bool), PublishedUpperProduct ε ρ G free) ∧
    PublishedMinorityRectangle ε (Real.exp 1) (1/2) ∧ PublishedOneWord ∧
    ∃ E K : ℝ, 0 < E ∧ 1 ≤ K ∧ Clock.Window E K := by
  obtain ⟨e,pe,he,tail⟩ := minority_rectangle_tail
  refine ⟨e,pe,he,?_⟩
  intro ε c d ep le cp dp sharp disk paper land
  have one : ∀ᶠ u : ℝ in atTop, d/2 ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ d+1 :=
    ((disk.eventually_const_lt (half_lt_self dp)).and (disk.eventually_lt_const
      (lt_add_one d))).mono fun _ h => ⟨h.1.le,h.2.le⟩
  obtain ⟨_,_,env⟩ := Pivotal.critical_envelope_from_two_sided_order (half_pos dp) one
  obtain ⟨E,K,Ep,K1,win⟩ := four_window_from_critical_orders centerDisk_masks
    (critical_orders_from_literature paper) env
  have family := published_strips_from_critical_limits centerDisk_masks paper (half_pos dp) one cp sharp
  obtain ⟨G,Gp,H⟩ := upper_product_from_landed cp sharp land
  have decay := tail ε le
  exact ⟨family,⟨G,Gp,H⟩,decay,one_word_from_window ep (H 1 true) Gp one_pos decay
    (Real.exp_pos _) (by norm_num) cp sharp dp disk Ep K1 win, E,K,Ep,K1,win⟩

#print axioms profile_inputs_from_critical_arms
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
