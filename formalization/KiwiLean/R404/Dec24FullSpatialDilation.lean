import KiwiLean.R404.Dec24SeparateStateAction
import KiwiLean.R404.Dec24BoundaryScaleTests
import KiwiLean.R404.Dec24GPSBoundaryPair
/-! Full GPS state under Euclidean spatial dilation, with neither a
Schoenflies assumption nor strictly easier approximants on *arbitrary*
parametrized quad tests. The mathematical input on the usual GPS space is
its compact metrizability, not that it is identified with a smaller chart model. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Topology TopologicalSpace MeasureTheory GPSPlane GPSBoundary GPSHereditary
open scoped ENNReal
def dilateBound (c:Factor)(s:Bound):Bound := push (r:=boundOrder) (scaleTests c) (fun h=>strict_changeAmbient (invFactor c) h) s
theorem continuous_dilateBound_fixed (c:Factor):Continuous (dilateBound c) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨O,op,rfl⟩)
  · exact isOpen_miss (r:=boundOrder) ((scaleTests c).symm q)
  · have eq:dilateBound c ⁻¹' hit O= hit (r:=boundOrder) (scaleTests c ⁻¹' O) := by
      ext s
      constructor
      · rintro ⟨q,qo,cq⟩
        exact ⟨(scaleTests c).symm q,by simpa only [mem_preimage,Homeomorph.apply_symm_apply],cq⟩
      · rintro ⟨q,qo,cq⟩
        exact ⟨scaleTests c q,qo,by change (scaleTests c).symm (scaleTests c q)∈s.crossed; rwa [Homeomorph.symm_apply_apply]⟩
    rw [eq]; exact isOpen_hit (op.preimage (scaleTests c).continuous)
theorem continuous_dilateBound_orbit (s:Bound):Continuous (fun c=>dilateBound c s) :=
  orbit_push_continuous (r:=boundOrder) scaleTests (fun c {_ _} h=>strict_changeAmbient (invFactor c) h) orbit_test_cont inv_orbit_test_cont s
theorem one_dilateBound (s:Bound) : dilateBound ⟨1,zero_lt_one⟩ s=s := by
  apply GPSHereditary.State.ext_crossed
  ext q
  change changeAmbient (scaleHomeo (invFactor ⟨1,zero_lt_one⟩)) q∈s.crossed ↔ q∈s.crossed
  have E:changeAmbient (scaleHomeo (invFactor ⟨1,zero_lt_one⟩)) q=q:=by
    apply ext_test;intro z;change (1:ℝ)⁻¹ • q.raw.val z = q.raw.val z;rw [inv_one,one_smul]
  rw [E]
theorem mul_dilateBound (g h:Factor)(s:Bound) :
    dilateBound (mulFactor g h) s=dilateBound g (dilateBound h s) := by
  apply GPSHereditary.State.ext_crossed
  ext q
  change changeAmbient _ q∈s.crossed ↔ changeAmbient _ (changeAmbient _ q)∈s.crossed
  have eq: changeAmbient (scaleHomeo (invFactor (mulFactor g h))) q =
    changeAmbient (scaleHomeo (invFactor h)) (changeAmbient (scaleHomeo (invFactor g)) q):=by
    apply ext_test;intro z;change (g.val*h.val)⁻¹ • q.raw.val z = h.val⁻¹ • g.val⁻¹ • q.raw.val z
    rw [smul_smul,mul_inv_rev]
  rw [eq]
variable [MetrizableSpace Bound]
local instance fullRealMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound
theorem cofinal_dilateBound (c:ℕ→Factor)(cs:Tendsto c atTop (𝓝 ⟨1,zero_lt_one⟩))
    (s:ℕ→Bound)(x:Bound)(sx:Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n=>dilateBound (c n) (s n)) atTop (𝓝 x) := by
  let : BaireSpace Factor := (isOpen_lt continuous_const (continuous_id:Continuous (id:ℝ→ℝ))).baireSpace
  apply BaireScaleRead.at_unit _ _ mulFactor one_dilateBound mul_dilateBound
    continuous_dilateBound_orbit continuous_dilateBound_fixed s c x sx
  intro g
  apply tendsto_subtype_rng.mpr
  have h:=((continuous_subtype_val.tendsto _).comp cs).const_mul g.val
  change Tendsto (fun n=>g.val*(c n).val) atTop (𝓝 g.val)
  simpa only [Function.comp_apply,one_mul,mul_one] using h
#print axioms cofinal_dilateBound
end KiwiLean.R404.Triangular.DiskThreshold
