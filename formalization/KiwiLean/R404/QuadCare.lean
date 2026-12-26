import KiwiLean.R404.QuadIncident

/-! The single segment law from incident arc geometry. The
conformal radius, limiting angles and probabilities are derived. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

open KiwiLean.R398.Arm.Transform.Stop Cardy

structure Board (D P Q : Rect) where
  sites : ℕ → Set Site
  dom : ∀ n, Domain (sites n)
  chart : ∀ n, Pointed (sites n)
  scale : ℕ → ℝ
  marks : ℕ → Triple
  big : Tendsto scale atTop atTop
  nested : Nested sites scale
  apart : ∃ c : ℝ, 1/2 < c ∧ ∀ᶠ n in atTop, QuadLimit.Gap (marks n) c
  base : Landmark sites scale (fun n => (chart n).edge 0)
  target : ∀ i, Landmark sites scale (fun n => (chart n).edge (marks n i))
  shores : ∀ᶠ n in atTop, ∃ t, Incident D P Q n t ((chart n).quad (dom n) (marks n))

theorem Board.price {D P Q : Rect} (p : Board D P Q) :
    ∃ a : Triple, QuadLimit.Spaced a ∧
      Tendsto (fun n => mass (link D P Q true n)) atTop (𝓝 (Phi a)) := by
  let E := fun n => (p.chart n).toDiskMap
  have large := p.base.big E p.big
  obtain ⟨c,cp,g⟩ := p.apart
  obtain ⟨a,w,l⟩ := spaced_limit g cp p.chart (p.base.stable E p.nested)
    (fun i => (p.target i).stable E p.nested)
  refine ⟨a,w,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  obtain ⟨R,δ,dp,est⟩ := w.uniform ep
  filter_upwards [large.eventually (eventually_ge_atTop R),
    Metric.tendsto_nhds.mp l δ dp,p.shores] with n big near shores
  obtain ⟨t,align⟩ := shores
  rw [Real.dist_eq,align.price]
  exact est (p.dom n) (p.chart n) big _ near

#print axioms Board.price

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
