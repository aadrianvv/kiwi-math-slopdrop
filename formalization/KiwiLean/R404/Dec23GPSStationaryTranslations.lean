import KiwiLean.R404.Dec23GPSPhysicalDilation
import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.TriangularArmTranslation
/-! Every subsequential weak law of the genuine homogeneous triangular
Voronoi state is invariant under every continuum translation.  No
conformal invariance, time-path limit, or regularity of an individual
quad indicator is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace GPSQuad
open scoped ENNReal Classical Topology

def translateAmbient (u:Plane):Plane≃ₜPlane where
  toFun x:=u+x
  invFun x:=x-u
  left_inv x:=by dsimp;abel
  right_inv x:=by dsimp;abel
  continuous_toFun:=continuous_const.add continuous_id
  continuous_invFun:=continuous_id.sub continuous_const

theorem translate_ambient_cont:Continuous (fun z:Plane×Plane=>translateAmbient z.1 z.2):=
  continuous_fst.add continuous_snd
theorem translate_inverse_cont:Continuous (fun z:Plane×Plane=>(translateAmbient z.1).symm z.2):=
  continuous_snd.sub continuous_fst

def translateState (u:Plane):State→State:=
  GPSHereditary.push (quadAction (translateAmbient u)) (robust_pull (translateAmbient u))
theorem continuous_translateState:Continuous (fun z:Plane×State=>translateState z.1 z.2):=
  GPSHereditary.continuous_push (fun u=>quadAction (translateAmbient u))
    (continuous_pull (fun u=>(translateAmbient u).symm) translate_inverse_cont translate_ambient_cont)
    (continuous_pull translateAmbient translate_ambient_cont translate_inverse_cont) (fun u=>robust_pull (translateAmbient u))
theorem measurable_translateState (u:Plane):Measurable (translateState u):=
  (continuous_translateState.comp ((continuous_const (y:=u)).prodMk continuous_id)).measurable

theorem translate_tile (R:ℝ)(i j:Site):
    translateAmbient (scaled R i) '' tile R j = tile R (i+j):=by
  ext u
  obtain ⟨v,rfl⟩:=(translateAmbient (scaled R i)).surjective u
  rw [(translateAmbient (scaled R i)).injective.mem_set_image]
  have d(k:Site):dist (translateAmbient (scaled R i) v) (scaled R (i+k))=dist v (scaled R k):=by
    change dist (scaled R i+v) _=_
    have c:scaled R (i+k)=scaled R i+scaled R k:=by simp only [scaled,equilateral_add,smul_add]
    rw [c]
    change dist (scaled R i+v) (scaled R i+scaled R k)=_
    simp only [dist_eq_norm,add_sub_add_left_eq_sub]
  constructor
  · intro h k
    obtain ⟨k,rfl⟩:=(Equiv.addLeft i).surjective k
    change dist (translateAmbient (scaled R i) v) (scaled R (i+j)) ≤ dist (translateAmbient (scaled R i) v) (scaled R (i+k))
    rw [d,d];exact h k
  · intro h k
    have H:=h (i+k)
    change dist (translateAmbient (scaled R i) v) (scaled R (i+j)) ≤ dist (translateAmbient (scaled R i) v) (scaled R (i+k)) at H
    simpa only [d] using H

theorem translate_encode (R:ℝ)(rp:0<R)(i:Site)(w:Config):
    translateState (scaled R i) (encode R rp w) = encode R rp (shiftConfig (-i) w):=by
  apply GPSHereditary.State.ext_crossed
  ext q
  change crossed (⋃z∈openSites w,tile R z) (pullQuad (translateAmbient (scaled R i)) q) ↔ _
  rw [←crossed_image]
  have eq:translateAmbient (scaled R i) '' (⋃z∈openSites w,tile R z) = ⋃z∈openSites (shiftConfig (-i) w),tile R z:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨j,op,yes⟩:=mem_iUnion₂.mp hy
      refine mem_iUnion₂.mpr ⟨i+j,?_,?_⟩
      · change w (-i+(i+j))=true
        rw [show -i+(i+j)=j by abel];exact op
      · rw [←translate_tile R i j];exact mem_image_of_mem _ yes
    · intro hx
      obtain ⟨j,op,yes⟩:=mem_iUnion₂.mp hx
      have cut:i+(-i+j)=j:=by abel
      have H:x∈translateAmbient (scaled R i) '' tile R (-i+j):=by
        rw [translate_tile,cut];exact yes
      obtain ⟨y,hy,rfl⟩:=H
      exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨-i+j,op,hy⟩)
  rw [eq];rfl

theorem true_lattice_translation {R:ℝ}(rp:0<R)(p:GPSMarks.Bias)(i:Site):
    MeasurePreserving (translateState (scaled R i)) (meshStateLaw (⟨R,rp⟩,p):Measure State)
      (meshStateLaw (⟨R,rp⟩,p):Measure State):=by
  refine ⟨measurable_translateState _,?_⟩
  let g:=shiftConfig (-i)
  have pres:=measurePreserving_shiftConfig p (-i)
  change ((siteLaw p).map (encode R rp)).map _=(siteLaw p).map (encode R rp)
  rw [Measure.map_map (measurable_translateState _) (continuous_encode R rp).measurable,
    show translateState (scaled R i) ∘ encode R rp=encode R rp ∘ g from funext (translate_encode R rp i),
    ←Measure.map_map (continuous_encode R rp).measurable pres.measurable,pres.map_eq]

private theorem invariant_varying_action {P X:Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space (ProbabilityMeasure X)]
    {u:ℕ→P}{v:P}{a:ℕ→ProbabilityMeasure X}{μ:ProbabilityMeasure X}{f:P→X→X}
    (ct:Continuous (fun z:P×X=>f z.1 z.2))(sc:Tendsto u atTop (𝓝 v))(weak:Tendsto a atTop (𝓝 μ))
    (same:∀n,MeasurePreserving (f (u n)) (a n:Measure X) (a n:Measure X))(me:Measurable (f v)):
    MeasurePreserving (f v) (μ:Measure X) (μ:Measure X):=by
  have move:Tendsto a atTop (𝓝 (μ.map (f v))):=by
    apply tendsto_probabilityMeasure_of_varying_map weak _ _ same ⟨me,rfl⟩ ∅ measure_empty
    intro k x y kin xin _
    exact (ct.tendsto (v,y)).comp ((sc.comp kin).prodMk_nhds xin)
  have eql:=tendsto_nhds_unique move weak
  exact ⟨me,congrArg (fun z:ProbabilityMeasure X=>(z:Measure X)) eql⟩

theorem weak_translation_invariance {R:ℕ→ℝ}(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (p:ℕ→GPSMarks.Bias){ν:ProbabilityMeasure State}
    (conv:Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,p n)) atTop (𝓝 ν))(u:Plane):
    MeasurePreserving (translateState u) (ν:Measure State) (ν:Measure State):=by
  choose i near using fun n=>exists_equilateral_center_near u (rp n)
  have cent:Tendsto (fun n=>scaled (R n) (i n)) atTop (𝓝 u):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (g:=fun n=>(2/3:ℝ)*(R n)⁻¹) (Eventually.of_forall fun _=>dist_nonneg)
      (Eventually.of_forall fun n=>by simpa only [dist_comm u] using near n)
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp inf).const_mul (2/3:ℝ)
  exact invariant_varying_action continuous_translateState cent conv
    (fun n=>true_lattice_translation (rp n) (p n) (i n)) (measurable_translateState u)

#print axioms translate_encode
#print axioms true_lattice_translation
#print axioms weak_translation_invariance
end KiwiLean.R404.Triangular.GPSPlane