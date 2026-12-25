import KiwiLean.R404.RingRoughRouteSignal

/-! Any two ranked annuli with positive slack admit a common middle
test using only the two-terminal path observations. Both errors are
paid unconditionally, before dividing by any conditioning mass. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def placedRadial {Ω : Type*} (G : ℕ → Ω → Config) (R : ℕ → ℝ)
    (z : ℕ → Site) (u i : ℝ) (n : ℕ) :=
  G n ⁻¹' (shiftConfig (z n) ⁻¹' radial (u*R n) ⌊i*R n⌋₊)

theorem observe_upper (charts : DomainCharts) {l r h s t : ℕ} {U V : ℝ}
    (scale : RoadScale l r h s U) (low : l*r ≤ t) (cut : V ≤ U-1)
    (room : 2*((t:ℝ)+2) < V) {E : Set Config}
    (clear : ∀ (u : Config) (A : InnerOrdered (l*r-1) (diskExit V) u), u ∉ E →
      ∀ i, min (A.start i).1.natAbs (A.start i).2.natAbs+100 < l*r-1+1) :
    {u | observe l r U u} ⊆ radial V t ∪ E := by
  intro u hit
  by_cases bad : u ∈ E
  · exact Or.inr bad
  obtain ⟨A⟩ := observe_ordered scale hit
  let B : InnerOrdered (l*r-1) (diskExit V) u :=
    { A with
      walk := fun i => by
        obtain ⟨z,hz,path⟩ := A.walk i
        exact ⟨z,cut.trans hz,path⟩ }
  obtain ⟨v,eq,present⟩ := ordered_free_fill B (clear u B bad)
  apply Or.inl
  apply included charts room
  exact ⟨v,eq.mono (compl_subset_compl.mpr (fun x hx =>
    (show latticeDist 0 x ≤ l*r-1 from hx).trans (by omega))),present⟩

theorem road_bracket {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R : ℕ → ℝ} (inf : Tendsto R atTop atTop) {z : ℕ → Site} (read : RoadReads μ G R z)
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∃ O : ℕ → Set Ω, eventCauchy μ O ∧ ∀ᶠ n in atTop,
      μ.real (placedRadial G R z u i n \ O n) ≤ ε ∧ μ.real (O n \ placedRadial G R z v j n) ≤ ε := by
  obtain ⟨C,cp,scales⟩ := road_scales ip ij (wide.trans vu)
  let a := (i+j)/2
  obtain ⟨m,⟨big,pay⟩,good⟩ := (((eventually_ge_atTop (4:ℕ)).and (sparse_width charts C ep)).and
    (observed_cauchy read (show 0 < a by unfold a; linarith)
      (show 4*a < u by unfold a;linarith) cp)).exists
  obtain ⟨B,_,price⟩ := microscopic_corner_tails ep
  have room := eventual_linear_clearance R inf (show 2*j < v by linarith) (2*(2+(B:ℝ)))
  have gap := eventual_linear_clearance R inf vu 1
  refine ⟨_,good,?_⟩
  filter_upwards [inf.eventually (scales m big),room,gap,inf.eventually (eventually_gt_atTop 0)]
    with n ready space cut rp
  let r := roadWidth a C m (R n)
  obtain ⟨scale,low⟩ := ready
  have bound : 2*((⌊j*R n⌋₊:ℝ)+2+B) < v*R n := by
    linarith only [space,Nat.floor_le (mul_nonneg (ip.trans ij).le rp.le)]
  have inner : (↑(C*m*r-1:ℕ):ℝ) ≤ ⌊j*R n⌋₊ := Nat.cast_le.mpr ((Nat.sub_le ..).trans low)
  obtain ⟨E,meas,cost,clean⟩ := price (show 2*((↑(C*m*r-1:ℕ):ℝ)+2+B) < v*R n by
    linarith only [bound,inner])
  have upper := observe_upper charts scale low (show v*R n ≤ u*R n-1 by linarith only [cut])
    (by linarith only [bound,Nat.cast_nonneg (α:=ℝ) B]) clean
  let F := shiftConfig (z n) ∘ G n
  have pres : MeasurePreserving F μ (siteLaw critical) :=
    (measurePreserving_shiftConfig critical _).comp (law n)
  constructor
  · refine (measureReal_mono (s₂:=F ⁻¹' badRow (C*m) r (m*r)) ?_).trans ?_
    · rintro ω ⟨hit,miss⟩
      exact by_contra fun ok => miss (radial_observed scale (row_good ok (fun _ _ _ _ => rfl)) hit)
    rw [pres.measureReal_preimage (bad_row_measurable ..).nullMeasurableSet]
    exact pay _ scale.pos
  refine (measureReal_mono (s₂:=F ⁻¹' E) ?_).trans ?_
  · rintro ω ⟨hit,miss⟩
    exact (upper hit).resolve_left miss
  rw [pres.measureReal_preimage meas.nullMeasurableSet]
  exact cost

#print axioms road_bracket
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
