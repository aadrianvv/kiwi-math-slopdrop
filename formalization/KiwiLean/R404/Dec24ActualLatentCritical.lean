import KiwiLean.R404.Dec24FullSpatialDilation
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
def fullEncode (R:ℝ)(rp:0<R)(w:Config):Bound where
  crossed := {F|embeddedCrossed (tiles (tile R) w) F.raw}
  closed := closed_boundary_coloring (Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv) ((exact_local_tiles rp).closed_tiles w)
  lower := fun h c=>(interior_subset h : embeddedOrder _ _) _ c
theorem continuous_fullEncode (R:ℝ)(rp:0<R):Continuous (fullEncode R rp) :=
  continuous_any_physical_record (exact_local_tiles rp) BoundaryTest.raw (fullEncode R rp) (fun _ _=>Iff.rfl)
theorem fullEncode_dilate (c:Factor){R:ℝ}(rp:0<R)(w:Config) :
    dilateBound c (fullEncode (c.val*R) (mul_pos c.2 rp) w)=fullEncode R rp w := by
  apply GPSHereditary.State.ext_crossed
  ext q
  change embeddedCrossed (tiles (tile (c.val*R)) w) (changeAmbient (scaleHomeo (invFactor c)) q).raw ↔
    embeddedCrossed (tiles (tile R) w) q.raw
  rw [crossing_changeAmbient]
  congr 1
  have E: scaleHomeo c '' (tiles (tile (c.val*R)) w) = tiles (tile R) w:=by
    simp only [tiles,image_iUnion,scale_tile c rp]
  rw [←E]
  apply Set.ext
  intro z
  change ((c.val)⁻¹ • z∈tiles (tile (c.val*R)) w) ↔ _
  constructor
  · intro h
    exact ⟨_,h,smul_inv_smul₀ c.2.ne' z⟩
  · rintro ⟨x,h,rfl⟩
    change c.val⁻¹ • (c.val • x)∈tiles (tile (c.val*R)) w
    rwa [inv_smul_smul₀ c.2.ne']
def mixedEncode (R:ℝ)(rp:0<R) (w:Config×Config) : Bound×State := (fullEncode R rp w.1,encode R rp w.2)
theorem continuous_mixedEncode (R:ℝ)(rp:0<R):Continuous (mixedEncode R rp) :=
  ((continuous_fullEncode _ _).comp continuous_fst).prodMk ((continuous_encode _ _).comp continuous_snd)

variable [MetrizableSpace Bound]
local instance mixFullMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound
local instance mixSecond : SecondCountableTopology State := (quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
def mixedDilation (c:Factor)(x:Bound×State) : Bound×State := (dilateBound c x.1,dilate c x.2)
theorem mixed_rounding (c:ℕ→Factor)(cs:Tendsto c atTop (𝓝 ⟨1,zero_lt_one⟩))(R:ℕ→ℝ)(rp:∀n,0<R n)
    (p:ℕ→ProbabilityMeasure (Config×Config))(v:ProbabilityMeasure (Bound×State))
    (near:Tendsto (fun n=>(p n).map (mixedEncode ((c n).val*R n) (mul_pos (c n).2 (rp n)))) atTop (𝓝 v)) :
    Tendsto (fun n=>(p n).map (mixedEncode (R n) (rp n))) atTop (𝓝 v) := by
  let a := fun n=>(p n).map (mixedEncode ((c n).val*R n) (mul_pos (c n).2 (rp n)))
  have pres (n):MeasurePreserving (mixedDilation (c n)) (a n:Measure (Bound×State))
      ((p n).map (mixedEncode (R n) (rp n)):Measure (Bound×State)):=by
    have ms:Measurable (mixedDilation (c n)):=((continuous_dilateBound_fixed _).measurable.comp measurable_fst).prodMk
      (((continuous_dilate.comp (continuous_const.prodMk continuous_id)).measurable).comp measurable_snd)
    refine ⟨ms,?_⟩
    change ((p n:Measure _).map _).map _ = _
    rw [Measure.map_map ms (continuous_mixedEncode _ _).measurable]
    apply congrArg (fun f:Config×Config→Bound×State=>(p n:Measure _).map f)
    funext w
    exact Prod.ext (fullEncode_dilate _ _ _) (dilate_encode _ _ _)
  apply tendsto_probabilityMeasure_of_varying_map near _ id pres (MeasurePreserving.id _) ∅ measure_empty
  intro k x y ik xy _
  have f:=cofinal_dilateBound _ (cs.comp ik) _ _ ((continuous_fst.tendsto _).comp xy)
  have g: Tendsto (fun n=>dilate (c (k n)) (x n).2) atTop (𝓝 (dilate ⟨1,zero_lt_one⟩ y.2)) :=
    (continuous_dilate.tendsto _).comp ((cs.comp ik).prodMk_nhds ((continuous_snd.tendsto _).comp xy))
  have one: dilate ⟨1,zero_lt_one⟩ y.2=y.2 := congrArg Prod.snd (dilateTwo_one (y.2,y.2))
  rw [one] at g
  exact f.prodMk_nhds g
#print axioms mixed_rounding
end KiwiLean.R404.Triangular.DiskThreshold
