import KiwiLean.R404.RingRoughRouteRegular

/-! Regularity turns the one-sided two-mesh estimate into ordinary
Cauchy convergence of the ranked events themselves. No event on a
limit sample space has to be chosen. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

private theorem reverse_gap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Set Ω} (a : MeasurableSet A) (b : MeasurableSet B) :
    μ.real (B \ A) = μ.real (A \ B) + μ.real B - μ.real A := by
  rw [measureReal_sdiff' a,measureReal_sdiff' b,union_comm B]
  ring

theorem RadialComparison.regular_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (prices : RoadPrices)
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R : ℕ → ℝ} (inf : Tendsto R atTop atTop) {z : ℕ → Site} (read : RadialComparison μ G R z)
    {u i : ℝ} (ip : 0 < i) (wide : 4*i < u) (reg : Regular u i) :
    eventCauchy μ (placedRadial G R z u i) := by
  intro ε ep
  have tiny : 0 < ε/10 := by positivity
  obtain ⟨d,dp,di,space,gap⟩ := reg.squeeze ip wide tiny
  let A := placedRadial G R z u i
  let B := placedRadial G R z (u-d) (i+d)
  have nest := read.nested_roads ip (lt_add_of_pos_right _ dp) space
    (sub_lt_self _ dp) tiny
  have up := inf.eventually (price_upper (u-d) (i+d) tiny)
  have low := inf.eventually (price_lower prices (sub_pos.mpr di) (sub_lt_self i dp)
    wide (lt_add_of_pos_right _ dp) tiny)
  have rev : ∀ᶠ n in atTop, μ.real (B n \ A n) ≤ 4*(ε/10) := by
    have diag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := tendsto_atTop.mpr fun w =>
      (eventually_ge_atTop (max w.1 w.2)).mono fun _ h => max_le_iff.mp h
    filter_upwards [diag.eventually nest,up,low] with n cheap high lo
    obtain ⟨ma,ea⟩ := placed_mass law R z u i n
    obtain ⟨mb,eb⟩ := placed_mass law R z (u-d) (i+d) n
    rw [reverse_gap ma mb,ea,eb]
    change μ.real (placedRadial G R z u i n \ placedRadial G R z (u-d) (i+d) n) ≤ ε/10 at cheap
    linarith only [cheap,high,lo,gap]
  have right : ∀ᶠ p : ℕ × ℕ in atTop, μ.real (A p.1 \ A p.2) ≤ ε/2 := by
    filter_upwards [nest,right_mesh.eventually rev] with p cheap high
    have sub : A p.1 \ A p.2 ⊆ (A p.1 \ B p.2) ∪ (B p.2 \ A p.2) := by
      intro x hx
      exact (em (x ∈ B p.2)).elim (fun h => .inr ⟨h,hx.2⟩) (fun h => .inl ⟨hx.1,h⟩)
    exact (measureReal_mono sub).trans
      ((measureReal_union_le ..).trans ((add_le_add cheap high).trans (by linarith)))
  have flip : Tendsto (Prod.swap : ℕ × ℕ → ℕ × ℕ) atTop atTop := tendsto_atTop.mpr fun w =>
    (eventually_ge_atTop w.swap).mono fun _ h => ⟨h.2,h.1⟩
  filter_upwards [right,flip.eventually right] with p left right
  exact (measureReal_union_le ..).trans ((add_le_add left right).trans_eq (add_halves ε))

theorem regular_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (prices : RoadPrices)
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R : ℕ → ℝ} (inf : Tendsto R atTop atTop) {z : ℕ → Site} (read : RoadReads μ G R z)
    {u i : ℝ} (ip : 0 < i) (wide : 4*i < u) (reg : Regular u i) :
    eventCauchy μ (placedRadial G R z u i) :=
  (comparison_of_roads charts law inf read).regular_cauchy prices law inf ip wide reg

#print axioms regular_cauchy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
