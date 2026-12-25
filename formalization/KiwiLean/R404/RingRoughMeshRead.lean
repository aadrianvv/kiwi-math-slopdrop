import KiwiLean.R404.RingRoughMeshCompare

/-! All prices are now sampled at the single integer mesh schedule
1,2,3,… . Repeated and skipped indices in a divergent sequence of real
scales do not affect a Cauchy read. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def meshIndex (N : ℝ) := ⌊N-1⌋₊
def anchor (N : ℝ) := meshRadius (meshIndex N)

theorem index_big : Tendsto meshIndex atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_id)

theorem anchor_big : Tendsto anchor atTop atTop := mesh_big.comp index_big

theorem anchor_bounds {N : ℝ} (np : 1 ≤ N) : anchor N ≤ N ∧ N < anchor N + 1 := by
  unfold anchor meshIndex meshRadius
  exact ⟨by linarith only [Nat.floor_le (sub_nonneg.mpr np)],
    by linarith only [Nat.lt_floor_add_one (N-1)]⟩

def IntegerPathPrices : Prop :=
  ∃ L : PortalCutoff,
    PositivePrices (portalSignals meshRadius (fun _ => 0) L ∪ atlasSignals meshRadius)

theorem reindex_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} (h : eventCauchy μ E) {f : ℕ → ℕ} (big : Tendsto f atTop atTop) :
    eventCauchy μ (fun k => E (f k)) := by
  intro ε pos
  have large : Tendsto (fun p : ℕ × ℕ => (f p.1,f p.2)) atTop atTop := by
    refine tendsto_atTop.mpr fun p => ?_
    exact ((big.comp left_mesh).eventually (eventually_ge_atTop p.1)).and
      ((big.comp right_mesh).eventually (eventually_ge_atTop p.2))
  exact large.eventually (h ε pos)

theorem IntegerPathPrices.read (prices : IntegerPathPrices) (charts : DomainCharts)
    (R : ℕ → ℝ) (inf : Tendsto R atTop atTop) :
    ∃ G : ℕ → ℝ → Config, (∀ k, MeasurePreserving (G k) uniform (siteLaw critical)) ∧
      Rim.RadialComparison uniform G R (fun _ => 0) ∧
      ∀ n i, atlasClean n i → ∀ T : Palette n, ∀ j,
        eventCauchy uniform (fun k => G k ⁻¹' atlasSignal i T j (anchor (R k))) := by
  obtain ⟨L,price⟩ := prices
  have ct : (atlasSignals meshRadius).Countable := by
    unfold atlasSignals
    repeat' refine countable_iUnion (fun _ => ?_)
    exact countable_range _
  have ms : ∀ E ∈ portalSignals meshRadius (fun _ => 0) L ∪ atlasSignals meshRadius,
      ∀ k, MeasurableSet (E k) := by
    rintro E (h|h)
    · exact shifted_portal_measurable _ _ _ E h
    simp only [atlasSignals,mem_iUnion,mem_range] at h
    obtain ⟨n,i,_,T,j,rfl⟩ := h
    exact fun _ => atlas_signal_measurable ..
  obtain ⟨G,law,read⟩ := sample_prices price ((portal_countable ..).union ct) ms
  let f := meshIndex ∘ R
  let F := fun k => G (f k)
  have fb : Tendsto f atTop atTop := index_big.comp inf
  have law' (k) : MeasurePreserving (F k) uniform (siteLaw critical) := law _
  have close : ∀ᶠ n in atTop, |R n-anchor (R n)| ≤ 1 := by
    filter_upwards [inf.eventually (eventually_ge_atTop 1)] with n np
    obtain ⟨lo,hi⟩ := anchor_bounds np
    rw [abs_of_nonneg (sub_nonneg.mpr lo)];linarith
  refine ⟨F,law',?_,?_⟩
  · refine Rim.RadialComparison.regrid charts law' inf (anchor_big.comp inf) close ?_
    refine compare_portals charts law' (anchor_big.comp inf) ?_
    intro v u a vu ap wide C cp
    filter_upwards [eventually_ge_atTop (L v u a C)] with m big q
    exact reindex_cauchy (read (fun n => shiftConfig 0 ⁻¹'
      Rim.portalSignal (Rim.portalGrid v u vu) a C m q (meshRadius n))
      (.inl (by simp only [portalSignals,mem_iUnion,mem_range]
                exact ⟨v,u,a,vu,ap,wide,C,cp,m,big,q,rfl⟩))) fb
  intro n i clear T j
  refine reindex_cauchy (read (fun k => atlasSignal i T j (meshRadius k)) (.inr ?_)) fb
  simp only [atlasSignals,mem_iUnion,mem_range]
  exact ⟨n,i,clear,T,j,rfl⟩

theorem IntegerPathPrices.prices (input : IntegerPathPrices) (charts : DomainCharts) : Rim.RoadPrices := by
  apply Rim.comparison_prices (μ:=uniform)
  intro R _ inf
  obtain ⟨G,law,cmp,_⟩ := input.read charts R inf
  exact ⟨G,law,cmp⟩

#print axioms IntegerPathPrices.prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
