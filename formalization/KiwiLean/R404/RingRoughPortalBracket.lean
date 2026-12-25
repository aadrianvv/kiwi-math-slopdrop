import KiwiLean.R404.RingRoughPortalScale

/-! The same comparison of ranked disks uses only countably many
straight-sided path observations. An intermediate outer polygon
permits both types of path to be tested in the same domain. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem portal_bracket {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R : ℕ → ℝ} (inf : Tendsto R atTop atTop) {z : ℕ → Site} (read : PortalReads μ G R z)
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∃ O : ℕ → Set Ω, eventCauchy μ O ∧ ∀ᶠ n in atTop,
      μ.real (placedRadial G R z u i n \ O n) ≤ ε ∧ μ.real (O n \ placedRadial G R z v j n) ≤ ε := by
  obtain ⟨p,vp,pu⟩ := exists_rat_btwn vu
  obtain ⟨q,pq,qu⟩ := exists_rat_btwn pu
  obtain ⟨a,ap,width,C,cp,scales⟩ := portal_scales ip ij (wide.trans vp)
  obtain ⟨m,⟨big,pay⟩,good⟩ := (((eventually_ge_atTop (4:ℕ)).and (sparse_width charts C ep)).and
    (portal_cauchy read pq ap width cp)).exists
  obtain ⟨B,_,price⟩ := microscopic_corner_tails ep
  have room := eventual_linear_clearance R inf (show 2*j < v by linarith) (2*(2+(B:ℝ)))
  have gap := eventual_linear_clearance R inf vp 1
  refine ⟨_,good,?_⟩
  filter_upwards [inf.eventually (scales m big),room,gap,inf.eventually (eventually_gt_atTop 0),
    inf.eventually (flat_disk pq).choose_spec.2]
    with n ready space cut rp box
  let r := roadWidth a C m (R n)
  obtain ⟨scale,low⟩ := ready
  have bound : 2*((⌊j*R n⌋₊:ℝ)+2+B) < v*R n := by
    linarith only [space,Nat.floor_le (mul_nonneg (ip.trans ij).le rp.le)]
  have inner : (↑(C*m*r-1:ℕ):ℝ) ≤ ⌊j*R n⌋₊ := Nat.cast_le.mpr ((Nat.sub_le ..).trans low)
  obtain ⟨E,meas,cost,clean⟩ := price (show 2*((↑(C*m*r-1:ℕ):ℝ)+2+B) < v*R n by
    linarith only [bound,inner])
  have upper := observe_upper charts scale low (show v*R n ≤ (p:ℝ)*R n-1 by linarith only [cut])
    (by linarith only [bound,Nat.cast_nonneg (α:=ℝ) B]) clean
  let F := shiftConfig (z n) ∘ G n
  have pres : MeasurePreserving F μ (siteLaw critical) :=
    (measurePreserving_shiftConfig critical _).comp (law n)
  constructor
  · refine (measureReal_mono (s₂:=F ⁻¹' badRow (C*m) r (m*r)) ?_).trans ?_
    · rintro ω ⟨hit,miss⟩
      have pqn := mul_le_mul_of_nonneg_right (pq.trans qu).le rp.le
      have qn := mul_le_mul_of_nonneg_right qu.le rp.le
      have top : pixelSites (portalGrid p q pq) (R n) ⊆ inside (u*R n-1) := by
        intro x hx
        exact lt_of_lt_of_le (show euclideanRadius x < (q:ℝ)*R n-1 from box.2 hx)
          (sub_le_sub qn le_rfl)
      exact by_contra fun ok => miss (ports_in scale box.1 top
        (radial_observed (scale.raise pqn) (row_good ok (fun _ _ _ _ => rfl)) hit))
    rw [pres.measureReal_preimage (bad_row_measurable ..).nullMeasurableSet]
    exact pay _ scale.pos
  refine (measureReal_mono (s₂:=F ⁻¹' E) ?_).trans ?_
  · rintro ω ⟨hit,miss⟩
    exact (upper (ports_out scale box.1 hit)).resolve_left miss
  rw [pres.measureReal_preimage meas.nullMeasurableSet]
  exact cost

#print axioms portal_bracket
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
