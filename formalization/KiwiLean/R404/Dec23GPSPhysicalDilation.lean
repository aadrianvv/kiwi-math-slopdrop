import KiwiLean.R404.Dec23GPSQuadAction
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import KiwiLean.R404.ShortcutWeakVaryingClock

/-! Exact changing-radius identity for the *original* triangular closed
Voronoi encoding. Pushing forward by a positive continuum dilation sends
the microscopic law at radius cR to the law at R. The action is jointly
continuous, not a continuity claim about the boundary of a fixed quad. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

abbrev Factor := {x : ℝ // 0<x}
def scaleHomeo (c : Factor) : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero c.val c.property.ne'
theorem scale_continuous : Continuous (fun z : Factor × Plane => scaleHomeo z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst).smul continuous_snd
theorem inverse_scale_continuous : Continuous (fun z : Factor × Plane => (scaleHomeo z.1).symm z.2) :=
  ((continuous_subtype_val.comp continuous_fst).inv₀ (fun z => z.1.property.ne')).smul continuous_snd

def dilate (c : Factor) : State → State :=
  GPSHereditary.push (GPSQuad.quadAction (scaleHomeo c)) (GPSQuad.robust_pull (scaleHomeo c))

theorem continuous_dilate : Continuous (fun z : Factor × State => dilate z.1 z.2) :=
  GPSHereditary.continuous_push (fun c => GPSQuad.quadAction (scaleHomeo c))
    (GPSQuad.continuous_pull (fun c => (scaleHomeo c).symm) inverse_scale_continuous scale_continuous)
    (GPSQuad.continuous_pull scaleHomeo scale_continuous inverse_scale_continuous)
    (fun c => GPSQuad.robust_pull (scaleHomeo c))

theorem scale_centers (c : Factor) {R : ℝ} (rp : 0<R) (i : Site) :
    scaleHomeo c (scaled (c.val*R) i) = scaled R i := by
  change c.val • ((c.val*R)⁻¹ • equilateral i) = R⁻¹ • equilateral i
  rw [smul_smul]
  congr 1
  field_simp [rp.ne',c.property.ne']

theorem scale_tile (c : Factor) {R : ℝ} (rp : 0<R) (i : Site) : scaleHomeo c '' tile (c.val*R) i = tile R i := by
  have D (x y : Plane) : dist (scaleHomeo c x) (scaleHomeo c y) = c.val * dist x y := by
    change dist (c.val • x) (c.val • y) = _
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos c.property,dist_eq_norm]
  ext u
  obtain ⟨v,rfl⟩ := (scaleHomeo c).surjective u
  rw [(scaleHomeo c).injective.mem_set_image]
  change (∀ y : Site, dist v _ ≤ dist v _) ↔ ∀ y : Site, dist (scaleHomeo c v) _ ≤ dist (scaleHomeo c v) _
  apply forall_congr' (fun y => ?_)
  rw [← scale_centers c rp i,← scale_centers c rp y,D,D]
  exact (mul_le_mul_iff_right₀ c.property).symm

theorem dilate_encode (c : Factor) {R : ℝ} (rp : 0<R) (w : Config) :
    dilate c (encode (c.val*R) (mul_pos c.property rp) w) = encode R rp w := by
  apply GPSHereditary.State.ext_crossed
  ext q
  change GPSQuad.crossed (⋃ z ∈ openSites w, tile (c.val*R) z) (GPSQuad.pullQuad (scaleHomeo c) q) ↔ _
  rw [← GPSQuad.crossed_image]
  have E : scaleHomeo c '' (⋃ z ∈ openSites w, tile (c.val*R) z) = ⋃ z ∈ openSites w, tile R z := by
    simp only [Set.image_iUnion,scale_tile c rp]
  rw [E]
  rfl

private theorem measurable_dilate (c : Factor) : Measurable (dilate c) := by
  have P : Continuous (fun x : State => (c,x)) := continuous_const.prodMk continuous_id
  exact (continuous_dilate.comp P).measurable

theorem dilate_law (c : Factor) {R : ℝ} (rp : 0<R) (b : GPSMarks.Bias) :
    MeasurePreserving (dilate c)
      (meshStateLaw (⟨c.val*R,mul_pos c.property rp⟩,b) : Measure State)
      (meshStateLaw (⟨R,rp⟩,b) : Measure State) := by
  have md := measurable_dilate c
  refine ⟨md,?_⟩
  change ((siteLaw b).map (encode _ _)).map (dilate c) = (siteLaw b).map (encode _ _)
  rw [Measure.map_map md (continuous_encode _ _).measurable,show dilate c ∘ encode _ (mul_pos c.property rp) = encode R rp from funext (dilate_encode c rp)]

private theorem law_continuous_action {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : P → X → X} {cs : ℕ → P} {c : P}
    {a b : ℕ → ProbabilityMeasure X} {v z : ProbabilityMeasure X}
    (hc : Continuous (fun p : P × X => f p.1 p.2)) (sc : Tendsto cs atTop (𝓝 c))
    (base : Tendsto a atTop (𝓝 v)) (hn : ∀ n, MeasurePreserving (f (cs n)) (a n : Measure X) (b n : Measure X))
    (hz : MeasurePreserving (f c) (v : Measure X) (z : Measure X)) : Tendsto b atTop (𝓝 z) := by
  apply tendsto_probabilityMeasure_of_varying_map base _ _ hn hz ∅ measure_empty
  intro k x y ki xi _
  exact (hc.tendsto (c,y)).comp ((sc.comp ki).prodMk_nhds xi)
  
theorem weak_law_dilate {v : ProbabilityMeasure State} {c : Factor} {cs : ℕ → Factor}
    (scale : Tendsto cs atTop (𝓝 c)) {R : ℕ → ℝ} (rp : ∀ n, 0<R n) (p : ℕ → GPSMarks.Bias)
    (base : Tendsto (fun n => meshStateLaw (⟨(cs n).val*R n,mul_pos (cs n).property (rp n)⟩,p n)) atTop (𝓝 v)) :
    Tendsto (fun n => meshStateLaw (⟨R n,rp n⟩,p n)) atTop (𝓝 (v.map (dilate c))) := by
  exact law_continuous_action (f:=dilate) continuous_dilate scale base
    (fun n => dilate_law (cs n) (rp n) (p n)) ⟨measurable_dilate c,rfl⟩

#print axioms continuous_dilate
#print axioms dilate_encode
#print axioms weak_law_dilate
end KiwiLean.R404.Triangular.GPSPlane
