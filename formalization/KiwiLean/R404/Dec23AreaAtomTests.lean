import KiwiLean.R404.Dec23RawAreaAtoms
import KiwiLean.R404.Dec23PhysicalOldCircleRead
/-! An actual GPS critical fixed-circle measurement is an atomic measure
in the fixed observation chart, regardless of which signed disks happen
to be joined. This identifies the critical weight vector pathwise, not
just in distribution or up to a possibly oscillating scalar. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Classical Topology

theorem weighted_atoms_on_borel (R:ℝ)(a:ℝ≥0)(V:Finset Site)(A:Set (ℝ×ℝ))(am:MeasurableSet A):
    (areaClusterMeasure R a V).toMeasure.real A =
      (a:ℝ)*∑z∈V,if areaPoint R z∈A then (1:ℝ) else 0:=by
  rw [areaClusterMeasure,FiniteMeasure.toMeasure_smul,measureReal_nnreal_smul_apply,FiniteMeasure.toMeasure_sum]
  congr 1
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih =>
      rw [Finset.sum_insert hn,Finset.sum_insert hn,measureReal_add_apply,ih]
      by_cases yes:areaPoint R x∈A
      · simp [areaSingleSite,measureReal_def,Measure.dirac_apply' _ am,yes]
      · simp [areaSingleSite,measureReal_def,Measure.dirac_apply' _ am,yes]

/-- At scale R take the fixed-annulus inner disk of radius b/4 and
the true outer tile circle of radius b. Coordinates below are in the
axial chart, exactly the pushforward of GPS's atomic measure. -/
def gpsAreaSites (R b:ℝ)(c:PhysicalPlane)(w:Config):Finset Site:=
  ((finite_circleReadBoard (R • asComplex c) (R*b/4-1)).toFinset).filter
    (fun z=>occupiedCircleGate (R • asComplex c) (R*b) w z)

def gpsPhysicalArea (R b:ℝ)(c:PhysicalPlane)(a:ℝ≥0)(w:Config):FiniteMeasure (ℝ×ℝ):=
  areaClusterMeasure R a (gpsAreaSites R b c w)

theorem critical_weight_is_fixed_measure {ι:Type*} [Fintype ι] (o:ι→PhysicalPlane)(idx:Site→ι)
    (R b:ℝ)(a:ℝ≥0)(W:Finset Site)(A:Set (ℝ×ℝ))(am:MeasurableSet A)(j:ι)
    (cell:∀z:Site,areaPoint R z∈A ↔ z∈W ∧ idx z=j)
    (inside:∀z∈W,idx z=j→dist (center z) (R • asComplex (o j))≤R*b/4)(v:ArmLabels):
    (gpsPhysicalArea R b (o j) a (shortcutThresholdConfig critical v)).toMeasure.real A =
      (a:ℝ)*criticalCellWeight W idx (oldCircleGate o idx R b v) j:=by
  rw [gpsPhysicalArea,weighted_atoms_on_borel R a _ A am]
  congr 1
  let V:=gpsAreaSites R b (o j) (shortcutThresholdConfig critical v)
  have eql:V.filter (fun z=>areaPoint R z∈A)=W.filter (fun z=>idx z=j ∧ oldCircleGate o idx R b v z):=by
    ext z
    constructor
    · intro h
      obtain ⟨hV,hA⟩:=Finset.mem_filter.mp h
      obtain ⟨zw,zi⟩:=(cell z).mp hA
      have g:occupiedCircleGate (R • asComplex (o j)) (R*b) (shortcutThresholdConfig critical v) z:=(Finset.mem_filter.mp hV).2
      exact Finset.mem_filter.mpr ⟨zw,zi,by simpa only [oldCircleGate,zi] using g⟩
    · intro h
      obtain ⟨zw,zi,g⟩:=Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(finite_circleReadBoard _ _).mem_toFinset.mpr ?_,?_⟩,(cell z).mpr ⟨zw,zi⟩⟩
      · change dist (center z) (R • asComplex (o j))≤R*b/4-1+1
        rw [sub_add_cancel];exact inside z zw zi
      · simpa only [oldCircleGate,zi] using g
  unfold criticalCellWeight
  change (∑z∈V,if areaPoint R z∈A then (1:ℝ) else 0)=_
  rw [←Finset.sum_filter,←Finset.sum_filter,eql]

#print axioms weighted_atoms_on_borel
#print axioms critical_weight_is_fixed_measure
end KiwiLean.R404.Triangular.RecordCross
end
