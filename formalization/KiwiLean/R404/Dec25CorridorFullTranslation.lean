import KiwiLean.R404.Dec25CorridorTranslatedQuads
import KiwiLean.R404.Dec24ActualLatentCritical

/-! Simultaneous changes of origin on the original full boundary-gauge
quad state. The proof uses hit/miss and compact metrizability, not
continuity of individual crossing indicators. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Topology TopologicalSpace MeasureTheory GPSPlane GPSBoundary GPSHereditary GPSQuad

def translateBound (u:GPSPlane.Plane)(s:Bound):Bound := push (r:=boundOrder) (shiftTests u) (fun h=>strict_translateAmbient (-u) h) s

theorem continuous_translateBound_fixed (c:GPSPlane.Plane):Continuous (translateBound c) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨O,op,rfl⟩)
  · exact isOpen_miss (r:=boundOrder) ((shiftTests c).symm q)
  · have eq:translateBound c ⁻¹' hit O= hit (r:=boundOrder) (shiftTests c ⁻¹' O) := by
      ext s
      constructor
      · rintro ⟨q,qo,cq⟩
        exact ⟨(shiftTests c).symm q,by simpa only [mem_preimage,Homeomorph.apply_symm_apply],cq⟩
      · rintro ⟨q,qo,cq⟩
        exact ⟨shiftTests c q,qo,by change (shiftTests c).symm (shiftTests c q)∈s.crossed; rwa [Homeomorph.symm_apply_apply]⟩
    rw [eq]; exact isOpen_hit (op.preimage (shiftTests c).continuous)
theorem continuous_translateBound_orbit (s:Bound):Continuous (fun u=>translateBound u s) :=
  orbit_push_continuous (r:=boundOrder) shiftTests (fun u {_ _} h=>strict_translateAmbient (-u) h) orbit_shift_cont inv_orbit_shift_cont s

theorem zero_translateBound (s:Bound):translateBound 0 s=s:=by
  apply GPSHereditary.State.ext_crossed
  ext q
  change changeAmbient (translateAmbient (-(0:GPSPlane.Plane))) q∈s.crossed ↔ q∈s.crossed
  have E:changeAmbient (translateAmbient (-(0:GPSPlane.Plane))) q=q:=by
    apply ext_test;intro z;change -(0:GPSPlane.Plane)+q.raw.val z=q.raw.val z;simp
  rw [E]
theorem add_translateBound (u v:GPSPlane.Plane)(s:Bound):
    translateBound (u+v) s=translateBound u (translateBound v s):=by
  apply GPSHereditary.State.ext_crossed
  ext q
  change changeAmbient _ q∈s.crossed ↔ changeAmbient _ (changeAmbient _ q)∈s.crossed
  have E:changeAmbient (translateAmbient (-(u+v))) q=
      changeAmbient (translateAmbient (-v)) (changeAmbient (translateAmbient (-u)) q):=by
    apply ext_test;intro z;change -(u+v)+q.raw.val z=(-v)+((-u)+q.raw.val z);abel
  rw [E]

section Top
variable [MetrizableSpace Bound]
local instance translationMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound

theorem cofinal_translateBound_zero (u:ℕ→GPSPlane.Plane)(uv:Tendsto u atTop (𝓝 0))
    (s:ℕ→Bound)(x:Bound)(sx:Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n=>translateBound (u n) (s n)) atTop (𝓝 x) := by
  apply BaireScaleRead.at_unit (0:GPSPlane.Plane) translateBound (·+·) zero_translateBound add_translateBound
    continuous_translateBound_orbit continuous_translateBound_fixed s u x sx
  intro g
  simpa only [add_zero] using uv.const_add g

theorem cofinal_translateBound (u:ℕ→GPSPlane.Plane)(v:GPSPlane.Plane)(uv:Tendsto u atTop (𝓝 v))
    (s:ℕ→Bound)(x:Bound)(sx:Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n=>translateBound (u n) (s n)) atTop (𝓝 (translateBound v x)):=by
  have h:Tendsto (fun n=>u n-v) atTop (𝓝 0):=by simpa only [sub_self] using uv.sub_const v
  have g:=((continuous_translateBound_fixed v).tendsto x).comp (cofinal_translateBound_zero _ h s x sx)
  apply g.congr
  intro n
  change translateBound v (translateBound (u n-v) (s n))= _
  rw [←add_translateBound,show v+(u n-v)=u n by abel]
end Top

theorem translate_boundaryFullEncode (R:ℝ)(rp:0<R)(i:Site)(w:Config):
    translateBound (GPSPlane.scaled R i) (boundaryFullEncode R rp w) = boundaryFullEncode R rp (shiftConfig (-i) w):=by
  apply GPSHereditary.State.ext_crossed
  ext q
  change embeddedCrossed (tiles (GPSPlane.tile R) w) (changeAmbient (translateAmbient (-(GPSPlane.scaled R i))) q).raw ↔
    embeddedCrossed (tiles (GPSPlane.tile R) (shiftConfig (-i) w)) q.raw
  rw [crossing_translateAmbient]
  have E:translateAmbient (GPSPlane.scaled R i) '' (tiles (GPSPlane.tile R) w) = tiles (GPSPlane.tile R) (shiftConfig (-i) w):=by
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
      have H:x∈translateAmbient (GPSPlane.scaled R i) '' GPSPlane.tile R (-i+j):=by rw [translate_tile,cut];exact yes
      obtain ⟨y,hy,rfl⟩:=H
      exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨-i+j,op,hy⟩)
  have P:translateAmbient (-(GPSPlane.scaled R i)) ⁻¹' (tiles (GPSPlane.tile R) w) =
      translateAmbient (GPSPlane.scaled R i) '' (tiles (GPSPlane.tile R) w):=by
    ext x
    change (-(GPSPlane.scaled R i)+x∈tiles (GPSPlane.tile R) w) ↔ _
    constructor
    · intro hx;exact ⟨_,hx,show GPSPlane.scaled R i+(-GPSPlane.scaled R i+x)=x by abel⟩
    · rintro ⟨y,hy,rfl⟩
      change -(GPSPlane.scaled R i)+(GPSPlane.scaled R i+y)∈tiles (GPSPlane.tile R) w
      simpa only [neg_add_cancel_left] using hy
  rw [P,E]

#print axioms translate_boundaryFullEncode
#print axioms cofinal_translateBound
end KiwiLean.R404.Triangular.DiskThreshold
end
