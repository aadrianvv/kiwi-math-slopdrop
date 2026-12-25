import KiwiLean.R404.RingRoughBuffered

/-! A sufficient positive crossing comparison for the disk amplitude.
Only the open-square price from the far mesh and the closed-square
price from the source mesh need upper controls. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def PositiveRingTransfer (ρ : ℝ) : Prop :=
  ∃ᶠ τ in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧
    ∀ d w : ℝ, 0 < d → 8*d ≤ w → w ≤ α →
      ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ), positiveMatch ρ τ ε d w δ η

theorem compact_of_positive {ρ τ ε d w a b δ η : ℝ}
    (tp : 0 < τ) (dp : 0 < d) (dw : 8*d ≤ w) (ap : 0 < a) (ab : 8*a ≤ b)
    (tiny : δ ∈ Icc (0:ℝ) (1/10000))
    (near : ∀ᶠ N : ℝ in atTop, ∀ Q : Quad, Window N Q → τ ≤ mass 1 Q.offsets →
       ∀ v ∈ compactValues ρ δ η a b N Q, |ringExperiment ρ δ η N Q - v| < ε)
    (cost : ∀ᶠ N : ℝ in atTop, ∀ Q, Window N Q →
       |ringExperiment ρ δ η N Q - ringExperiment ρ (δ/2) η N Q| ≤ ε)
    (read : ∀ᶠ N : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) (1/10000), ∀ t : ℝ,
      ∀ Q : Quad, Window N Q → τ ≤ mass 1 Q.offsets → ∀ v ∈ bufferedValues ρ s t d w N Q,
        |ringExperiment ρ s t N Q - (v.1-v.2)| < ε)
    (pair : positiveMatch ρ τ ε d w δ η) : compactMatch ρ τ (7*ε) a b δ η := by
  filter_upwards [pair,near,read] with N go closeN readN
  intro Q win active
  filter_upwards [go Q win active,near,read,cost] with M found closeM readM pay
  obtain ⟨P,winP,angles,V,U,dom,rng,D,E,z,t,rfl,rfl,yes,no⟩ := found
  have actN : τ ≤ mass 1 (D.quad dom z).offsets := by linarith only [active,tp]
  have actM : τ ≤ mass 1 (E.quad rng t).offsets := by linarith only [active,tp,angles]
  have src : D.compactRing z a b ρ δ η N ∈ compactValues ρ δ η a b N (D.quad dom z) :=
    ⟨V,dom,D,z,rfl,a,⟨by linarith,le_rfl⟩,b,⟨le_rfl,by linarith⟩,rfl⟩
  have dst : E.compactRing t a b ρ δ η M ∈ compactValues ρ δ η a b M (E.quad rng t) :=
    ⟨U,rng,E,t,rfl,a,⟨by linarith,le_rfl⟩,b,⟨le_rfl,by linarith⟩,rfl⟩
  refine ⟨_,winP,angles,_,src,_,dst,?_⟩
  have micro : δ/2 ∈ Icc (0:ℝ) (1/10000) := by
    constructor <;> linarith only [tiny.1,tiny.2]
  have low := readN δ tiny η _ win actN _
    ⟨V,dom,D,z,rfl,d/2,⟨le_rfl,by linarith⟩,2*w,⟨by linarith,le_rfl⟩,rfl⟩
  have high := readM (δ/2) micro η _ winP actM _
    ⟨U,rng,E,t,rfl,d,⟨by linarith,le_rfl⟩,w,⟨le_rfl,by linarith⟩,rfl⟩
  dsimp only at low high
  rw [show 3*d/2-d/2 = d by ring, show 3*w-2*w = w by ring] at low
  rw [show 3*d/2-d = d/2 by ring, show 3*w-w = 2*w by ring] at high
  linarith only [yes,no,(abs_lt.mp low).1,(abs_lt.mp high).2,(abs_le.mp (pay _ winP)).2,
    (abs_lt.mp (closeN _ win actN _ src)).2,(abs_lt.mp (closeM _ winP actM _ dst)).1]


theorem stable_of_positive_rings (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (transfer : PositiveRingTransfer ρ) : Stable (ringExperiment ρ) := by
  refine (transfer.and_eventually self_mem_nhdsWithin).mono ?_
  rintro τ ⟨step,tp⟩
  have pos : 0 < τ := tp
  obtain ⟨l,lp,base⟩ := ring_support_floor charts rp rs pos
  let ε := l*τ/84
  have ep : 0 < ε := div_pos (mul_pos lp pos) (by norm_num)
  obtain ⟨α,ap,pairs⟩ := step ε ep
  obtain ⟨d,w,ds,dw,small,read⟩ := buffered_values_close rs pos ep ap
  obtain ⟨a,b,aa,ab,_,close⟩ := compact_values_close rs pos ep ap
  have tiny : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Icc (0:ℝ) (1/10000) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/10000 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with δ low high
    exact ⟨(show 0 < δ from low).le,high.le⟩
  refine ((pairs d w ds dw small).and_eventually
    (base.and (tiny.and (half_square_error charts rp rs ep)))).mono ?_
  rintro δ ⟨run,lower,smallδ,cost⟩
  refine (run.and_eventually (lower.and cost)).mono ?_
  rintro η ⟨pair,floor,changeδ⟩
  have near := close.mono fun _ price => price δ smallδ η
  have matchQ := compact_of_positive pos ds dw aa ab smallδ near changeδ read pair
  refine supports_via_compact_match pos lp (by unfold ε; linarith) floor ?_ matchQ
  filter_upwards [near] with N pay
  intro Q win active v isV
  exact (pay Q win active v isV).trans (by linarith only [ep])

theorem sharp_of_positive_rings (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (transfer : PositiveRingTransfer ρ) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_rings charts rp rs (stable_of_positive_rings charts rp rs transfer)

#print axioms compact_of_positive
#print axioms stable_of_positive_rings
#print axioms sharp_of_positive_rings
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
