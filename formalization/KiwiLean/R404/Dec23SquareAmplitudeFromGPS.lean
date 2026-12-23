import KiwiLean.R404.Dec23GPSAtomicPivotalMean
import KiwiLean.R404.Dec23SquareAmplitudeFromPivots
/-! Raw weak convergence and a bounded local second moment of the
actual GPS Eq. (4.2) suffice to transfer the centered sharp disk
asymptotic to the original square. No scalar expectation convergence
or calibrated square amplitude is part of the stochastic input. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory Function Metric
open scoped ENNReal NNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm Clock GPSBump
local instance : MeasurableSpace (FiniteMeasure ℂ):=borel _
local instance : BorelSpace (FiniteMeasure ℂ):=⟨rfl⟩

/-- At coarse meshes the measure can be defined to be zero: the
theorem and the literature prior both quantify only η→0. -/
def faceSites (R:ℝ):Finset Site:=if 2 ≤ R then (finite_euclideanDisk (R/2)).toFinset else ∅
def atomScale (R:ℝ):ℝ≥0 := ⟨(R^2*fourArm R)⁻¹,inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (weight_nonneg _))⟩
def siteProb : ProbabilityMeasure Config := ⟨siteLaw critical,inferInstance⟩
def law (R:ℝ):ProbabilityMeasure (FiniteMeasure ℂ):=
  siteProb.map (pivots (faceSites R) (atomScale R) (mesh R) (fun x=>important x R))

theorem measurable_important {R:ℝ} {x:Site} (hx:x∈faceSites R):MeasurableSet (important x R) := by
  by_cases big:2 ≤ R
  · have near:euclideanRadius x<R/2:=by simpa only [faceSites,ite_eq_left big,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hx
    have deep:euclideanRadius x+1 ≤ R:=by linarith
    have nonneg:0≤euclideanRadius x:=norm_nonneg _
    have bound:0≤R+euclideanRadius x:=by linarith
    rw [important,circle_first_contact deep]
    exact (measurable_alternating bound (disk_bounds x R).1).preimage (measurePreserving_shiftConfig critical x).measurable
  simp [faceSites,big] at hx

/-- GPS (2013), Thm 4.3 on the fixed annulus 1/2≤|z|≤1 and Lemma
4.5 on the single fixed interior ball B(0,3/8). This does not assume
convergence of any expected observable or any shape ratio. -/
structure FixedAnnularGPS : Prop where
  weak : ∃v:ProbabilityMeasure (FiniteMeasure ℂ),Tendsto law atTop (𝓝 v)
  second : ∃C:ℝ,0≤C ∧ ∀ᶠ R:ℝ in atTop,
    Second (law R:Measure (FiniteMeasure ℂ)) (fun μ=>(μ:Measure ℂ).real (ball 0 (3/8:ℝ))) C

theorem expectation_from_fixed_annulus (gps:FixedAnnularGPS):ProbeConvergence := by
  intro b bp small
  obtain ⟨v,weak⟩:=gps.weak
  obtain ⟨C,c0,second⟩:=gps.second
  have supp:∀z∉ball (0:ℂ) (3/8:ℝ),bump b bp z=0 := by
    intro z h
    rw [Metric.mem_ball,dist_zero_right] at h
    apply bump_zero_of_far bp
    linarith only [not_lt.mp h,small]
  have S:=GPSBump.weighted_sum_limit (fun _:ℝ=>siteProb) faceSites atomScale mesh (fun R x=>important x R)
    (fun _ _ h=>measurable_important h) weak isOpen_ball.measurableSet (bump b bp)
    (fun z=>(hat_mem bp z).1) (fun z=>(hat_mem bp z).2) supp c0 second
  refine ⟨_,S.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R big
  have rp:0<R:=by linarith
  have sub:box ⌊b*R⌋₊⊆faceSites R := by
    intro x hx
    have cut:(siteRadius x:ℝ) ≤ b*R:=(Nat.le_floor_iff (mul_pos bp rp).le).mp (mem_box.mp hx)
    have smallR: 2*b<1/2:=by linarith
    have inside:euclideanRadius x < R/2 := by
      nlinarith only [euclideanRadius_le_two_siteRadius x,cut,mul_lt_mul_of_pos_right smallR rp]
    simpa only [faceSites,ite_eq_left big,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using inside
  have equal:(∑x∈box ⌊b*R⌋₊,prob x R*bump b bp (mesh R x))=
      ∑x∈faceSites R,prob x R*bump b bp (mesh R x) :=
    Finset.sum_subset sub (fun x _ hx=>by rw [sample_off bp rp hx,mul_zero])
  change (R^2*fourArm R)⁻¹*(∑x∈faceSites R,prob x R*bump b bp (mesh R x))=_
  rw [←equal,firstMoment,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

theorem square_amplitude_from_raw_gps {T:ℝ→Set Site} {C d:ℝ}
    (disk:DiskInput T C d) (gps:FixedAnnularGPS) : ∃c:ℝ,0<c ∧ Sharp fourArm c :=
  square_amplitude_from_expected_pivotal disk (expectation_from_fixed_annulus gps)

#print axioms measurable_important
#print axioms expectation_from_fixed_annulus
#print axioms square_amplitude_from_raw_gps
end KiwiLean.R404.Triangular.PivotalTest