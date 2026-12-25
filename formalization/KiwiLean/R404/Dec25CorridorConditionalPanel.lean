import KiwiLean.R404.Dec25CorridorPositiveFormula
import KiwiLean.R404.Dec25CorridorTwoNormalizers

/-! A finite observer conditioned on one of its own bits. No common
denominator across resolutions is assumed, only a positive lower bound.
This estimate is for a whole Boolean formula of simultaneous bits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory
open scoped Classical BigOperators

universe u

def panelCost (I : Type*) [Fintype I] : ℝ :=
  (Fintype.card (I→Bool) : ℝ) * (2:ℝ)^(Fintype.card I) + 1

theorem panelCost_pos (I : Type*) [Fintype I] : 0 < panelCost I := by
  unfold panelCost
  positivity

theorem conditional_panel_cost {X Y:Type u}{I:Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X)[IsFiniteMeasure μ](ν:Measure Y)[IsFiniteMeasure ν]
    (a:X→I→Prop)(b:Y→I→Prop)(slot:I)(accept:(I→Prop)→Prop)
    (am:∀i,MeasurableSet {x|a x i})(bm:∀i,MeasurableSet {y|b y i})
    {c D:ℝ}(cp:0<c)(dn:0≤D)
    (ca:c≤μ.real {x|a x slot})(cb:c≤ν.real {y|b y slot})
    (on:∀F:Finset I,
      |μ.real (cylinder (fun i=>{x|a x i}) F ∅)-
       ν.real (cylinder (fun i=>{y|b y i}) F ∅)|≤D):
    |μ.real {x|a x slot ∧ accept (a x)} / μ.real {x|a x slot} -
     ν.real {y|b y slot ∧ accept (b y)} / ν.real {y|b y slot}|≤panelCost I*D/c := by
  classical
  let T:Finset (I→Bool):=Finset.univ.filter (fun v=>v slot=true ∧ accept (fun i=>v i=true))
  have num {Z:Type u} (p:Z→I→Prop):
      {x|wireBits (fun i=>{z|p z i}) x∈T}={x|p x slot ∧ accept (p x)}:=by
    ext x
    have eq: (fun i=>wireBits (fun j=>{z|p z j}) x i=true)=p x:=by
      funext i
      exact propext (by simp [wireBits])
    change wireBits (fun i=>{z|p z i}) x ∈ T ↔ _
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    exact and_congr_left (fun _=>by simp [wireBits])
  have den {Z:Type u} (p:Z→I→Prop):
      cylinder (fun i=>{x|p x i}) {slot} ∅ ={x|p x slot}:=by ext; simp [cylinder]
  have fj:=joint_formula_cost μ ν _ _ am bm dn on T
  rw [num a,num b] at fj
  have gj:=on {slot}
  rw [den a,den b] at gj
  calc _ ≤ (↑T.card*((2:ℝ)^Fintype.card I*D)+D)/c:=
          two_normalizers cp ca cb measureReal_nonneg
            (measureReal_mono (fun _ h=>h.1)) fj gj
       _ ≤ panelCost I*D/c:=by
          apply div_le_div_of_nonneg_right _ cp.le
          rw [panelCost,add_mul,one_mul,mul_assoc]
          exact add_le_add_left (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_univ T)) (by positivity)) _

#print axioms conditional_panel_cost
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
