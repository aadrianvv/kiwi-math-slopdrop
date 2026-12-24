import KiwiLean.R404.Dec24GPSUncensoredResponse
import KiwiLean.R404.Dec24GPSWiredBoxTranslations

/-! A microscopic particle and its mesoscopic coarse block in the same
original wired critical configuration. The box is purely geometrical;
all prices are probabilities under the actual critical law. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal

structure AreaProbe (c : ℝ) (U : Set Site) where
  center : Site
  offset : Site
  scale : ℝ
  scale_pos : 1≤scale
  close : offset∈disk scale
  b : ℕ
  m : ℕ
  j : ℕ
  bmin : 5≤b
  bwide : 20≤b*1024^m
  cheap : (1-c)^j≤1/2
  target : disk (100*scale)⊆boxAround 0 b
  refDomain : Set Site
  dom : Domain (translatedRegion center U)
  refDom : Domain refDomain
  mainRoom : boxAround 0 ((b*1024^m)*4^j)⊆translatedRegion center U
  refRoom : boxAround 0 (b*1024^m)⊆refDomain
  fresh : inner scale⊆refDomain

namespace AreaProbe
variable {c : ℝ} {U : Set Site}
def site (P : AreaProbe c U) : Site := P.center+P.offset
def block (P : AreaProbe c U) : Set Site := spatialTarget P.center (disk (100*P.scale))
def particle (P : AreaProbe c U) : Set Config := occupiedSites U {P.site}
def boxHit (P : AreaProbe c U) : Set Config := wiredMeets U P.block
def weight (P : AreaProbe c U) : ℝ := (reachLaw P.refDomain (100*P.scale)).real (occupiedSites P.refDomain {P.offset})
def arm (P : AreaProbe c U) : ℝ := diskProb (49*P.scale)
def error (P : AreaProbe c U) (p : ℝ) : ℝ := 2*((circuitFailureFactor p c)^P.m+(1-c)^P.j)
def Away (P : AreaProbe c U) (T : Set Site) : Prop :=
  Disjoint (translatedRegion P.center T) (boxAround 0 ((P.b*1024^P.m)*4^P.j))

theorem site_in_block (P : AreaProbe c U) : P.site∈P.block := by
  refine ⟨P.offset,?_,rfl⟩
  have h : euclideanRadius P.offset≤P.scale:=P.close
  have h' := P.scale_pos
  change euclideanRadius P.offset≤100*P.scale
  linarith

theorem away_mono (P : AreaProbe c U) {T S : Set Site} (e : T⊆S) (far : P.Away S) : P.Away T :=
  far.mono_left (preimage_mono e)

theorem weight_le (P : AreaProbe c U) : P.weight≤P.arm :=
  reference_short_arm P.scale_pos P.refDom P.fresh P.close

theorem error_nonneg (P : AreaProbe c U) {p : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c) :
    0≤P.error p :=
  mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (circuitFailureFactor_bounds rs search).1.le _)
    (pow_nonneg (sub_nonneg.mpr search.le_one) _))

theorem response (P : AreaProbe c U) {p : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) {T : Set Site} (far : P.Away T) :
    let μ:=siteLaw critical
    let G:=wiredMeets U T
    |μ.real (P.particle∩G)-P.weight*μ.real (P.boxHit∩G)|≤P.error p*P.arm*μ.real (P.boxHit∩G) := by
  let V:=translatedRegion P.center U
  let S:=translatedRegion P.center T
  have boxeq : wiredMeets U T=shiftConfig P.center ⁻¹' wiredMeets V S := by
    conv_lhs=>rw [←restore_spatial_target P.center T]
    exact spatial_wired_box _ _ _
  have f : P.particle=shiftConfig P.center ⁻¹' occupiedSites V {P.offset} := spatial_wired_occupied _ _ _
  have h : P.boxHit=shiftConfig P.center ⁻¹' reach V (100*P.scale) := spatial_wired_coarse _ _ _
  have measurable := (wiredMeets_local V S).measurableSet P.dom.1
  have fine:=original_joint_wired (siteLaw critical) P.center (measurePreserving_shiftConfig critical P.center)
    (occupiedSites_measurable P.dom.1 {P.offset}) measurable
  have coarse:=original_joint_wired (siteLaw critical) P.center (measurePreserving_shiftConfig critical P.center)
    (reach_measurable P.dom.1 (100*P.scale)) measurable
  dsimp only
  rw [boxeq,f,h,fine,coarse]
  exact uncensored_wired_response rs search env P.scale_pos P.bmin P.bwide P.cheap P.target P.close
    P.dom P.refDom P.mainRoom P.refRoom P.fresh far

end AreaProbe
#print axioms AreaProbe.response
end KiwiLean.R404.GPSOccupation
end
