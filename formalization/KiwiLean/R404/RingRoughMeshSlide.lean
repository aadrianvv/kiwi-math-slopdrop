import KiwiLean.R404.RingRoughSignalSnapshot

/-! Sliding a ranked annulus between two mesh schedules differing by
at most one lattice layer. The only probabilistic loss is an ordinary
arm near one of the enlarged hole's four microscopic corners. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem mesh_slide {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts)
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R S : ℕ → ℝ} (inf : Tendsto S atTop atTop)
    (close : ∀ᶠ n in atTop, |R n-S n| ≤ 1) (z : ℕ → Site)
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∀ᶠ n in atTop,
      μ.real (placedRadial G R z u i n \ placedRadial G S z v j n) ≤ ε := by
  obtain ⟨B,_,price⟩ := microscopic_corner_tails ep
  have jp := ip.trans ij
  have up : 0 < u := by linarith
  filter_upwards [close,inf.eventually (eventually_gt_atTop 0),
    eventual_linear_clearance S inf ij i,eventual_linear_clearance S inf vu u,
    eventual_linear_clearance S inf (show 2*j < v by linarith) (2*(2+(B:ℝ))),
    (inf.const_mul_atTop jp).eventually (eventually_ge_atTop (1:ℝ))]
    with n near pos inner outer space one
  have cap : v*S n ≤ u*R n := by
    linarith only [outer,mul_le_mul_of_nonneg_left (abs_le.mp near).1 up.le]
  have low : ⌊i*R n⌋₊ ≤ ⌊j*S n⌋₊ := Nat.floor_mono (by
    linarith only [inner,mul_le_mul_of_nonneg_left (abs_le.mp near).2 ip.le])
  have room : 2*((⌊j*S n⌋₊:ℝ)+2+B) < v*S n := by
    linarith only [space,Nat.floor_le (mul_nonneg jp.le pos.le)]
  obtain ⟨E,meas,cost,clean⟩ := price room
  let F := shiftConfig (z n) ∘ G n
  have pres := (measurePreserving_shiftConfig critical (z n)).comp (law n)
  refine (measureReal_mono (s₂:=F ⁻¹' E) ?_).trans ?_
  · rintro ω ⟨hit,miss⟩
    by_contra ok
    apply miss
    have bound : 2*((⌊j*S n⌋₊:ℝ)+2) < v*S n := by
      linarith only [room,Nat.cast_nonneg (α:=ℝ) B]
    have prev : F ω ∈ radial (u*R n) ⌊i*R n⌋₊ := hit
    have shifted := radial_shifted_ordered (S:=v*S n) 0 ((Nat.one_le_floor_iff _).mpr one)
      (by rw [latticeDist_self,add_zero]; exact low)
      (by rw [latticeDist_self];push_cast;linarith only [cap,bound])
      (by rw [euclideanRadius_zero,add_zero];exact cap) prev
    rw [show shiftConfig 0 (F ω) = F ω by funext x;simp [shiftConfig]] at shifted
    obtain ⟨A⟩ := shifted
    exact included charts bound (ordered_free_fill A (clean _ A ok))
  rw [pres.measureReal_preimage meas.nullMeasurableSet]
  exact cost

#print axioms mesh_slide
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
