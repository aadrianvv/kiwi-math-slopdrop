import KiwiLean.R404.Dec24FullSpatialDilation
import KiwiLean.R404.Dec24ProductActionAtUnit
import KiwiLean.R404.Dec24GPSLiteralTileState
import KiwiLean.R404.Dec24LatentCriticalGraph
import KiwiLean.R404.Dec24SynchronizedUniformLabels
/-! Critical state in the *original* full test space and signed state
on native charts, on one threshold field for every positive real mesh.
The GPS critical cluster-area functional may now keep its original domain;
one need not prove it factors through a restricted list of quad tests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open TopologicalSpace Set Filter Topology MeasureTheory GPSPlane GPSBoundary GPSQuad GPSMarks KiwiLean.R398.Arm
open scoped ENNReal
def boundaryFullEncode (R:ℝ)(rp:0<R)(w:Config):Bound where
  crossed := {F|embeddedCrossed (tiles (tile R) w) F.raw}
  closed := closed_boundary_coloring (Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv) ((exact_local_tiles rp).closed_tiles w)
  lower := fun h c=>(interior_subset h : embeddedOrder _ _) _ c
theorem continuous_boundaryFullEncode (R:ℝ)(rp:0<R):Continuous (boundaryFullEncode R rp) :=
  continuous_any_physical_record (exact_local_tiles rp) BoundaryTest.raw (boundaryFullEncode R rp) (fun _ _=>Iff.rfl)
theorem boundaryFullEncode_dilate (c:Factor){R:ℝ}(rp:0<R)(w:Config) :
    dilateBound c (boundaryFullEncode (c.val*R) (mul_pos c.2 rp) w)=boundaryFullEncode R rp w := by
  apply GPSHereditary.State.ext_crossed
  ext q
  change embeddedCrossed (tiles (tile (c.val*R)) w) (changeAmbient (scaleHomeo (invFactor c)) q).raw ↔
    embeddedCrossed (tiles (tile R) w) q.raw
  rw [crossing_changeAmbient]
  have E: scaleHomeo c '' (tiles (tile (c.val*R)) w) = tiles (tile R) w:=by
    simp only [tiles,image_iUnion,scale_tile c rp]
  have P:scaleHomeo (invFactor c) ⁻¹' tiles (tile (c.val*R)) w =
      scaleHomeo c '' tiles (tile (c.val*R)) w:=by
    ext z
    change ((c.val)⁻¹ • z∈tiles (tile (c.val*R)) w) ↔ _
    constructor
    · intro h
      exact ⟨_,h,smul_inv_smul₀ c.2.ne' z⟩
    · rintro ⟨x,h,rfl⟩
      change c.val⁻¹ • (c.val • x)∈tiles (tile (c.val*R)) w
      rwa [inv_smul_smul₀ c.2.ne']
  rw [P,E]
def mixedEncode (R:ℝ)(rp:0<R) (w:Config×Config) : Bound×State := (boundaryFullEncode R rp w.1,encode R rp w.2)
theorem continuous_mixedEncode (R:ℝ)(rp:0<R):Continuous (mixedEncode R rp) :=
  ((continuous_boundaryFullEncode _ _).comp continuous_fst).prodMk ((continuous_encode _ _).comp continuous_snd)

variable [MetrizableSpace Bound]
local instance mixFullMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound
local instance mixSecond : SecondCountableTopology State := (quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
def mixedDilation (c:Factor)(x:Bound×State) : Bound×State := (dilateBound c x.1,dilate c x.2)
omit [MetrizableSpace Bound] in
theorem mixed_coupled_dilation (c:Factor){R:ℝ}(rp:0<R)(p:ProbabilityMeasure (Config×Config)):
    MeasurePreserving (mixedDilation c) ((p.map (mixedEncode (c.val*R) (mul_pos c.2 rp))):Measure (Bound×State))
      ((p.map (mixedEncode R rp)):Measure (Bound×State)):=by
  have ms:Measurable (mixedDilation c):=((continuous_dilateBound_fixed c).measurable.comp measurable_fst).prodMk
    (((continuous_dilate.comp (continuous_const.prodMk continuous_id)).measurable).comp measurable_snd)
  refine ⟨ms,?_⟩
  change ((p:Measure (Config×Config)).map _).map (mixedDilation c)=(p:Measure (Config×Config)).map (mixedEncode R rp)
  rw [Measure.map_map ms (continuous_mixedEncode _ _).measurable]
  apply congrArg (fun f:Config×Config→Bound×State=>(p:Measure (Config×Config)).map f)
  funext w
  exact Prod.ext (boundaryFullEncode_dilate c rp w.1) (dilate_encode c rp w.2)

omit [MetrizableSpace Bound] in
private theorem native_dilate_unit (x:State) : GPSPlane.dilate ⟨1,zero_lt_one⟩ x=x := by
  have E:(GPSPlane.dilate ⟨1,zero_lt_one⟩ x,GPSPlane.dilate ⟨1,zero_lt_one⟩ x)=(x,x):= GPSPlane.dilateTwo_one (x,x)
  exact (Prod.mk.inj E).1

theorem mixed_sequential (c:ℕ→Factor)(cs:Tendsto c atTop (𝓝 ⟨1,zero_lt_one⟩))
    (x:ℕ→Bound×State)(y:Bound×State)(xy:Tendsto x atTop (𝓝 y)):
    Tendsto (fun n=>mixedDilation (c n) (x n)) atTop (𝓝 y) :=
  DiskRounding.product_action_at_unit (X:=Bound) (Y:=State) (⟨1,zero_lt_one⟩:Factor) dilateBound GPSPlane.dilate
    cofinal_dilateBound GPSPlane.continuous_dilate native_dilate_unit c cs x y xy

theorem mixed_rounding (c:ℕ→Factor)(cs:Tendsto c atTop (𝓝 ⟨1,zero_lt_one⟩))(R:ℕ→ℝ)(rp:∀n,0<R n)
    (p:ℕ→ProbabilityMeasure (Config×Config))(v:ProbabilityMeasure (Bound×State))
    (near:Tendsto (fun n=>(p n).map (mixedEncode ((c n).val*R n) (mul_pos (c n).2 (rp n)))) atTop (𝓝 v)) :
    Tendsto (fun n=>(p n).map (mixedEncode (R n) (rp n))) atTop (𝓝 v) :=
  tendsto_probabilityMeasure_of_varying_map (X:=Bound×State) (S:=Bound×State) near (fun n=>mixedDilation (c n)) id
    (fun n=>mixed_coupled_dilation (c n) (rp n) (p n)) (MeasurePreserving.id (v:Measure (Bound×State))) ∅ measure_empty
    (fun k x y ik xy _=>mixed_sequential (fun n=>c (k n)) (cs.comp ik) x y xy)
#print axioms mixed_rounding
end KiwiLean.R404.Triangular.DiskThreshold
