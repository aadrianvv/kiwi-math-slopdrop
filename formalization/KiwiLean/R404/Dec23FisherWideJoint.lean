import KiwiLean.R404.Dec23FisherWindowModel
import KiwiLean.R404.Dec23MacroscopicArmWindow
import KiwiLean.R404.Dec23PhysicalStripRusso
/-! The native critical 803:1 window, localized Russo stability and genuine
Harris circuit extension at physical scale are independent of disk amplitude. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

theorem joint_geometry_of_short_budget {Λ b v δ k U V:ℝ}
    (Λ0:0≤Λ)(bp:0<b)(vp:0<v)(δp:0<δ)(kp:0<k)(Up:0<U)(V1:1≤V)(raw:ShortJointBudget Λ v δ k U V):
    ∃a q k U:ℝ,JointFisherGeometry Λ b a q k U:=by
  obtain ⟨a,q,ap,qp,_,strip⟩:=record_stripWindow_scale Λ0 V1 vp
  let q':=min q 1
  have qp':0<q':=lt_min qp zero_lt_one
  have q1':q'≤1:=min_le_right _ _
  obtain ⟨k',U',kp',Up',wide⟩:=two_sided_arms_widen ap δp bp qp' q1' kp Up
  refine ⟨a,q',k',U',ap,qp',q1',kp',Up',?_⟩
  have posScale:∀ᶠ R:ℝ in atTop, 2≤a*R:=
    ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [raw.laws,wide,posScale] with R controls extend height p near
  obtain ⟨arms,rect⟩:=controls p near
  have both (t:Icc (0:ℝ) 1) (cl:|(t:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|):StripWindow t q' ⌊a*R⌋₊:=by
    obtain H:=strip (by linarith only [height]) (cl.trans near) (rect t cl)
    exact ⟨qp',fun n a b=>(min_le_left _ _).trans (H.lower n a b)⟩
  have flip:|(unitInterval.symm p:ℝ)-(critical:ℝ)|=|(p:ℝ)-(critical:ℝ)|:=by
    rw [show (unitInterval.symm p:ℝ)-(critical:ℝ)=(critical:ℝ)-(p:ℝ) by change 1-(p:ℝ)-1/2=1/2-(p:ℝ);ring,abs_sub_comm]
  have red:=both p le_rfl
  refine ⟨red,both _ flip.le,?_⟩
  intro z L hL h
  rw [fullPlaneArm_measureReal_eq_origin]
  exact extend p red arms L hL h

#print axioms joint_geometry_of_short_budget
end KiwiLean.R404.Triangular
end
