import KiwiLean.R404.Dec25CorridorElbowPrice
import KiwiLean.R404.Dec25CorridorSeamCoupling

/-! A fixed Bool × Fin n signature for a genuine three-quarter leaf.
Inactive or same-direction gate queries have zero slots on every mesh.
The quoted cost is uniform even if the test interacts with other leaves. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R404.GPSRoom
open scoped Classical

def elbowBits (U:Rect)(c:Site)(q:Quadrant)(T:Bool→Finset ℤ)(base:Bool→ℤ)
    (r h s n:ℕ)(P Q:Set Site)(b:Bool)(u:Config):Slot (Bool×Fin n)→Bool:=
  let D:=elbowBaseDomain U c q
  let L:=elbowLevels c q s
  let E:=elbowExtra T c q s
  let active:=crossActive (n:=n) L base r (r+(h+1)+2) E D
  oppositeReads (fun i=>i.1) (bits (fun j=>(elbowRect U c q j).sites∩openSites (sameColour b u)) P Q
    (maskedPatch active (fun i:Bool×Fin n=>boxAround (crossCenter L base r i) r)) (fun i=>i.1))

theorem same_mesh_elbow (U:Rect)(c:Site)(q:Quadrant)(T:Bool→Finset ℤ)(base:Bool→ℤ)
    (r h s n:ℕ)(P Q:Set Site)(b:Bool)(u:Config):
    let I:=CrossI (elbowLevels c q s) base r (r+(h+1)+2) n (elbowExtra T c q s) (elbowBaseDomain U c q)
    read (fun v=>(elbowRect U c q v).sites∩openSites (sameColour b u)) P Q
      (fun i:I=>boxAround (crossCenter (elbowLevels c q s) base r i.val) r) (fun i=>i.val.1) ↔
      accepts (fun i:Bool×Fin n=>i.1) (elbowBits U c q T base r h s n P Q b u):=by
  let L:=elbowLevels c q s
  exact pruned_rail_panel (ι:=Bool×Fin n)
    (fun v=>(elbowRect U c q v).sites∩openSites (sameColour b u)) P Q
    (crossActive (n:=n) L base r (r+(h+1)+2) (elbowExtra T c q s) (elbowBaseDomain U c q))
    (fun i:Bool×Fin n=>boxAround (crossCenter L base r i) r) (fun i=>i.1)

structure ElbowFrame (U:Rect)(c:Site)(q:Quadrant)(T:Bool→Finset ℤ)(base:Bool→ℤ)
    (r h H n:ℕ)(P Q:Set Site):Prop where
  scale : r+2≤h
  nonzero : 0<r
  fine : 20≤3*(h+1)+1
  room : 3*(h+1)+1≤H
  domain : FixedBy (T false) (T true) (elbowBaseDomain U c q)
  source : FixedBy (T false) (T true) P
  sink : FixedBy (T false) (T true) Q
  clear : ∀v,offLevels (T v) (elbowLevels c q (3*(h+1)) v) (r+(h+1)+2)
  span : ∀v z,z∈U.sites→base v≤axisCoord (!v) z ∧ axisCoord (!v) z<base v+((n*r:ℕ):ℤ)
  bankGap : ∀z∈P,∀v∈Q,2*H<latticeDist z v

theorem physical_elbow_price {K:ℝ}(kp:0≤K)
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ)):
    ∃ C ξ:ℝ,0<C ∧ 0<ξ ∧ ∀ {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
      {g:Ω→Config},MeasurePreserving g μ (siteLaw critical) →
      ∀(U:Rect)(c:Site)(q:Quadrant)(T:Bool→Finset ℤ)(base:Bool→ℤ)(r h H n:ℕ)(P Q:Set Site)(b:Bool),
      ElbowFrame U c q T base r h H n P Q →
      μ.real (errors {x|across (elbowBaseDomain U c q∩openSites (sameColour b (g x))) P Q}
        {x|accepts (fun i:Bool×Fin n=>i.1) (elbowBits U c q T base r h (3*(h+1)) n P Q b (g x))})
      ≤ (2*n:ℕ)*(K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ))+
        ((T false).card+(T true).card+3:ℕ)*(C*((((r+(h+1):ℕ):ℝ))/H)^ξ):=by
  obtain ⟨C,ξ,cp,xp,estimate⟩:=latched_elbow_price kp shell
  refine ⟨C*(4:ℝ)^ξ,ξ,by positivity,xp,?_⟩
  intro Ω _ μ _ g law U c q T base r h H n P Q b f
  let s:=3*(h+1)
  let a:=s+1
  let D:=elbowBaseDomain U c q
  let E:Set Config:={u|¬ (across (D∩openSites (sameColour b u)) P Q ↔
    accepts (fun i:Bool×Fin n=>i.1) (elbowBits U c q T base r h s n P Q b u))}
  have event:μ.real (errors {x|across (D∩openSites (sameColour b (g x))) P Q}
    {x|accepts (fun i:Bool×Fin n=>i.1) (elbowBits U c q T base r h s n P Q b (g x))})≤
      (siteLaw critical).real E:=by
    apply (measureReal_mono (s₂:=g ⁻¹' E) ?_).trans
    · exact ENNReal.toReal_mono (measure_ne_top _ _) (law.measure_preimage_le E)
    intro x h'
    change ¬(_ ↔ _)
    change (_ ∧ ¬ _) ∨ (_ ∧ ¬ _) at h'
    tauto
  have batch:=estimate (J:=Unit) U c q T base r h s a H n (by dsimp [s];omega)
    f.scale f.nonzero f.fine f.room (by have hr:=f.scale; dsimp [a,s];omega) (le_refl _)
    (fun _=>P) (fun _=>Q) (fun _=>b) f.domain (fun _=>f.source) (fun _=>f.sink) f.clear f.span (fun _=>f.bankGap)
  have pay:(siteLaw critical).real E≤(2*n:ℕ)*(K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ))+
    ((T false).card+(T true).card+3:ℕ)*(C*((a:ℝ)/H)^ξ):=by
    simpa only [E,D,exists_const,same_mesh_elbow] using batch
  apply (event.trans pay).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have small:(a:ℝ)≤4*(r+(h+1):ℕ):=by exact_mod_cast (show a≤4*(r+(h+1)) by dsimp [a,s];omega)
  calc C*((a:ℝ)/H)^ξ ≤ C*((4:ℝ)*(((r+(h+1):ℕ):ℝ)/H))^ξ :=by
         apply mul_le_mul_of_nonneg_left _ cp.le
         apply Real.rpow_le_rpow (by positivity) _ xp.le
         rw [←mul_div_assoc]
         exact div_le_div_of_nonneg_right small (Nat.cast_nonneg _)
       _ = (C*(4:ℝ)^ξ)*(((r+(h+1):ℕ):ℝ)/H)^ξ :=by rw [Real.mul_rpow (by norm_num) (by positivity),mul_assoc]
#print axioms same_mesh_elbow
#print axioms physical_elbow_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


