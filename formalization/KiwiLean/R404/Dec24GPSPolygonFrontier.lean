import KiwiLean.R404.Dec24GPSLineNull
import KiwiLean.R404.Dec24GPSCellMapping

/-! Continuity sets for a random annular area in physical Euclidean coordinates.
Invariance in law is required only for a countable family of rotations fixing
the annulus centre. Half-spaces may be open or closed independently. The
centre must avoid their supporting lines; no boundary mass assumption,
moment estimate, or common coupling of rotations is required. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

def linearRead (v z : ℝ × ℝ) : ℝ := v.1*z.1+v.2*z.2
def crossRead (v z : ℝ × ℝ) : ℝ := v.1*z.2-v.2*z.1
def rotationAbout (c : ℝ × ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  c + rationalRotation t (z-c)

theorem rotationAbout_continuous (c : ℝ × ℝ) (t : ℝ) : Continuous (rotationAbout c t) :=
  continuous_const.add ((rationalRotation_continuous t).comp (continuous_id.sub continuous_const))

theorem rationalRotation_zero (z : ℝ × ℝ) : rationalRotation 0 z = z := by
  rcases z with ⟨x,y⟩
  simp [rationalRotation]

theorem rotationAbout_zero (c z : ℝ × ℝ) : rotationAbout c 0 z = z := by
  simp [rotationAbout,rationalRotation_zero]

private theorem read_rot (v z : ℝ×ℝ) (t : ℝ) :
    linearRead v (rationalRotation t z) =
      ((1-t^2)*linearRead v z+2*t*crossRead v z)/(1+t^2) := by
  simp only [linearRead,crossRead,rationalRotation]
  ring

/-- All fixed affine lines that miss the annulus centre have zero limiting
area under the rotation-invariant random finite measure, in every direction. -/
theorem rotation_invariant_area_affine_line_null {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (area : Ω → FiniteMeasure (ℝ × ℝ)) (ma : Measurable area) (c v : ℝ × ℝ)
    {a : ℝ} (az : a ≠ 0)
    (hinv : ∀ n : ℕ, IdentDistrib (fun w => (area w).map (rotationAbout c n)) area ρ ρ) :
    ρ {w | (area w : Measure (ℝ × ℝ)) {z | linearRead v (z-c) = a} ≠ 0} = 0 := by
  let L : Set (ℝ × ℝ) := {z | linearRead v (z-c) = a}
  have mL : MeasurableSet L :=
    (isClosed_eq (by unfold linearRead; fun_prop) continuous_const).measurableSet
  let D (n : ℕ) := rotationAbout c n ⁻¹' L
  have zero : D 0 = L := by
    ext z
    change rotationAbout c (0:ℕ) z ∈ L ↔ z ∈ L
    rw [Nat.cast_zero,rotationAbout_zero]
  have escape (z : ℝ × ℝ) : ∀ᶠ n : ℕ in atTop, z ∉ D n := by
    apply (rationalRotatedLine_escapes az (linearRead v (z-c),crossRead v (z-c))).mono
    intro n misses hits
    apply misses
    change linearRead v (rotationAbout c n z-c) = a at hits
    rw [rotationAbout,add_sub_cancel_left,read_rot] at hits
    exact (div_eq_iff (by positivity)).mp hits |>.trans (mul_comm _ _)
  let read := fun ν : FiniteMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ)).real L
  have measRead : Measurable read :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe mL).comp measurable_subtype_coe)
  have read_eq (n : ℕ) (w : Ω) : read ((area w).map (rotationAbout c n)) =
      (area w : Measure (ℝ × ℝ)).real (D n) := by
    change ((area w).map (rotationAbout c n) : Measure (ℝ × ℝ)).real L = _
    simp only [D,Measure.real,(area w).map_apply' (rotationAbout_continuous c n).measurable.aemeasurable mL]
  have law (n : ℕ) : IdentDistrib (fun w => (area w : Measure (ℝ × ℝ)).real (D n))
      (fun w => (area w : Measure (ℝ × ℝ)).real (D 0)) ρ ρ := by
    have H := (hinv n).comp measRead
    simpa only [Function.comp_def,read_eq,read,zero] using H
  simpa only [zero,L] using
    random_mass_of_escaping_equal_laws ρ area ma D
      (fun n => (rotationAbout_continuous c n).measurable mL) escape law

/-- Every finite intersection of open or closed affine half-planes, each
with supporting line off-centre, is an almost sure continuity set. -/
theorem rotation_invariant_area_polygon_frontier {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (area : Ω → FiniteMeasure (ℝ × ℝ))
    (ma : Measurable area) (c : ℝ × ℝ) (v : ι → ℝ × ℝ) (offset : ι → ℝ)
    (openFace : ι → Bool) (coff : ∀ i, offset i ≠ 0)
    (hinv : ∀ n : ℕ, IdentDistrib (fun w => (area w).map (rotationAbout c n)) area ρ ρ) :
    ∀ᵐ w ∂ρ, (area w : Measure (ℝ × ℝ))
      (frontier (⋂ i, if openFace i then {z | linearRead (v i) (z-c) < offset i}
                                   else {z | linearRead (v i) (z-c) ≤ offset i})) = 0 := by
  classical
  let L (i : ι) := {z | linearRead (v i) (z-c) = offset i}
  let H (i : ι) := if openFace i then {z | linearRead (v i) (z-c) < offset i}
                                 else {z | linearRead (v i) (z-c) ≤ offset i}
  have faces (i : ι) : frontier (H i) ⊆ L i := by
    have cm : Continuous (fun z => linearRead (v i) (z-c)) := by unfold linearRead; fun_prop
    cases e : openFace i
    · simpa only [H,e,Bool.false_eq_true,ite_false,L] using frontier_le_subset_eq cm (continuous_const (y := offset i))
    · simpa only [H,e,ite_true,L] using frontier_lt_subset_eq cm (continuous_const (y := offset i))
  have hull : frontier (⋂ i, H i) ⊆ ⋃ i, frontier (H i) := by
    rw [←frontier_compl,compl_iInter]
    simpa using (Finset.univ.frontier_biUnion_subset (fun i => (H i)ᶜ))
  have zero (i) : ∀ᵐ w ∂ρ, (area w : Measure (ℝ × ℝ)) (L i) = 0 := by
    rw [ae_iff]
    exact rotation_invariant_area_affine_line_null ρ area ma c (v i) (coff i) hinv
  filter_upwards [ae_all_iff.mpr zero] with w hw
  exact measure_mono_null (hull.trans (iUnion_mono faces)) (measure_iUnion_null (fun i => hw i))

/-- A weak GPS state-and-area law now gives the joint state and *actual*
fixed half-open polygon mass from rotational covariance alone, without
assuming the limiting cell mass law or its boundary regularity. -/
theorem critical_state_and_fixed_polygon
    {A X ι : Type*} [PseudoMetricSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype ι]
    {μn : ℕ → ProbabilityMeasure A} {μ : ProbabilityMeasure A}
    (hWeak : Tendsto μn atTop (𝓝 μ)) (state : A → X) (cs : Continuous state)
    (area : A → FiniteMeasure (ℝ × ℝ)) (ca : Continuous area) (ma : Measurable area)
    (c : ℝ × ℝ) (v : ι → ℝ × ℝ) (offset : ι → ℝ) (openFace : ι → Bool)
    (coff : ∀ i, offset i ≠ 0)
    (hinv : ∀ n : ℕ, IdentDistrib (fun w => (area w).map (rotationAbout c n)) area (μ : Measure A) μ) :
    let cell := ⋂ i, if openFace i then {z | linearRead (v i) (z-c) < offset i}
                                   else {z | linearRead (v i) (z-c) ≤ offset i}
    Tendsto (fun n => (μn n).map (fun w => (state w,(area w : Measure (ℝ × ℝ)).real cell))) atTop
      (𝓝 (μ.map (fun w => (state w,(area w : Measure (ℝ × ℝ)).real cell)))) := by
  dsimp only
  apply critical_state_and_fixed_cell hWeak state cs area ca ma
  · apply MeasurableSet.iInter
    intro i
    have cm : Continuous (fun z => linearRead (v i) (z-c)) := by unfold linearRead; fun_prop
    cases e : openFace i
    · exact measurableSet_le cm.measurable measurable_const
    · exact measurableSet_lt cm.measurable measurable_const
  · exact ae_iff.mp (rotation_invariant_area_polygon_frontier (μ : Measure A) area ma c v offset openFace coff hinv)

#print axioms critical_state_and_fixed_polygon
#print axioms rotation_invariant_area_affine_line_null
#print axioms rotation_invariant_area_polygon_frontier
end KiwiLean.R404.UnmarkedArea
end
