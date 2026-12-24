import KiwiLean.R404.NolinMarkerFromFour

/-! Supply the strip family, exponential rectangle tail and one-arm
comparison using the four-arm inputs at one sufficiently small threshold. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set Filter Clock KiwiLean.R398.Arm
open scoped Topology

theorem profile_inputs_from_four :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε ρ G c d C : ℝ} {D : ℝ → Set Site} {free : Bool}, 0 < ε → ε ≤ e →
    PublishedUpperProduct ε ρ G free → 0 < G → 0 < ρ → 0 < c → 0 < d →
    (∀ᶠ R in atTop, BoundaryCircle (D R) R C) →
    Sharp (fun R => annularWeight (D R)) c →
    Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 d) →
    FixedCircleFourUpper D C → PrintedNolinFour ε →
    (∀ t : ℝ, 0 < t → t < 1/2 → ∃ q g γ : ℝ, PublishedStrips t q g γ) ∧
    PublishedMinorityRectangle ε (Real.exp 1) (1/2) ∧ PublishedOneWord := by
  obtain ⟨e,pe,he,tail⟩ := minority_rectangle_tail
  refine ⟨e,pe,he,?_⟩
  intro ε ρ G c d C D free ep le upper Gp rp cp dp circles sharp4 disk mixed src
  have eh := le.trans_lt he
  have family := published_strips_from_printed_four ep eh cp dp circles sharp4 disk mixed src
  have decay := tail ε le
  have sharp := center_from_physical_annuli (disk_domains_of_boundary_circles circles) cp sharp4
  obtain ⟨q,g,γ,strips⟩ := family ε ep eh
  obtain ⟨E,Ep,K,K1,win⟩ := window_from_one_inner circles mixed strips src sharp
  exact ⟨family,decay,one_word_from_window ep upper Gp rp decay
    (Real.exp_pos _) (by norm_num) cp sharp.powerOrder dp disk Ep K1 win⟩

#print axioms profile_inputs_from_four
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
