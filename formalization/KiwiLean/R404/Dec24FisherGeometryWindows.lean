import KiwiLean.R404.Dec23PhysicalStripBridge
import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.Dec23FisherInputCore
/-! All geometric FISHER inputs from two ordinary fixed-aspect strip estimates:
reflection gives the attachment-blocker and shield, and a single unconditioned
strip window supplies *all three* prepared reservoir events. The microscopic
cutoff 80 ensures the shield at radius floor(t/4) is in the proved range. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory RectPivotal RectangleCrossing
open scoped ENNReal Topology

theorem quarter_circuit_eq (z:Site)(t:ℕ) : closedShortcutCircuit z (t/4)=closedCircuitRSWEvent z t := by
  ext ω
  constructor
  · rintro ⟨C,col⟩
    refine ⟨C.val,C.property.1,fun x hx=>?_⟩
    have low:=C.boundary_lower hx
    exact ⟨by omega,C.boundary_subset_box hx,col x hx⟩
  · rintro ⟨C,cc,read⟩
    let A:AnnularCandidate z (t/4):= ⟨C,cc,fun x hx=>by have h:=read x hx; exact ⟨by omega,h.2.1⟩⟩
    exact ⟨A,fun x hx=>(read x hx).2.2⟩
theorem vertical_closed_eq {s:ℕ} : closedVerticalCrossing s = R398.flipColors ⁻¹' verticalRect (s:ℤ) (-3*(s:ℤ)) s (6*s) := by
  ext ω
  have ar:axisRectangle (s:ℤ) (-3*(s:ℤ)) s (6*s)=attachmentRectangle s:=by
    unfold axisRectangle attachmentRectangle;push_cast;ring_nf
  have col: openSites (R398.flipColors ω) = {x | ω x = false} := by
    ext x;change (!ω x)=true ↔ ω x=false;cases ω x <;> decide
  constructor
  · rintro ⟨a,b,aa,bb,walk⟩
    refine ⟨b,a,by omega,by push_cast;omega,?_⟩
    rw [col,ar];exact walk.symm
  · rintro ⟨b,a,bb,aa,walk⟩
    rw [col,ar] at walk
    exact ⟨a,b,by push_cast at aa;omega,by omega,walk.symm⟩

theorem closed_blocker_from_window {s m J:ℕ}{p:Set.Icc (0:ℝ) 1}{q:ℝ}
    (W:StripWindow (unitInterval.symm p) q m)(hm:1≤m)(hs:0<s)(hJ:6≤J)(size:6*s≤J*m) :
    q^(2*J+1)≤(siteLaw p).real (closedVerticalCrossing s) := by
  rw [vertical_closed_eq,(Pivotal.measurePreserving_flipColors p).measureReal_preimage
    ((KiwiLean.R398.Arm.local_verticalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)).nullMeasurableSet]
  exact W.vertical hm _ _ (by omega) hs (Nat.mul_le_mul_right s hJ) size

theorem prepared_from_window {s t m J:ℕ}{p:Set.Icc (0:ℝ) 1}{q:ℝ}
    (W:StripWindow p q m)(hm:1≤m)(Jbig:100≤J)(range:22*t≤J*m)
    (tbig:80≤t)(ht:0<t)(hlarge:480*t≤s)(r:RectangleCrossing s)(C:StripColumns s t) :
    let a:=q^(2*J+1); r.PreparedRSW ht hlarge C p (a^4) (a^4) a := by
  have each (i:Fin C.size) :=
    let X:=r.prepareStrip ht hlarge C i
    W.reservoirTests hm (by omega:20≤t) Jbig range (stripColumn t (C.index i)) X.peak (gridCenter t X.grid.val) X.peak_column X.center_near
  exact ⟨fun i=>(each i).1,fun i=>(each i).2.1,fun i=>(each i).2.2⟩

/-- Both arm powers refer to the unconditioned actual origin cluster, including
infinite clusters, at all required positive integer radii. All remaining scale
inputs are now literally just the two strip windows, including small s. -/
theorem fisher_from_two_strips {s m J:ℕ}{p:Set.Icc (0:ℝ) 1}{K k q:ℝ}
    (openW:StripWindow p q m)(shut:StripWindow (unitInterval.symm p) q m)
    (hm:1≤m)(hJ:100≤J)(scale:22*s≤J*m)(s0:0<s)
    (arms:∀ L:ℕ,0<L→L≤4*s →
      k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
      (siteLaw p).real (fullPlaneArm 0 L) ≤ K*(L:ℝ)^(-armExponent)) :
    let a:=q^(2*J+1); FisherPublishedInputs s 80 p K k (a^4) (min a 1) (a^4) (a^4) a := by
  apply FisherPublishedInputs.of_arm_shield_blocker_strip
  · intro L hl hi;rw [←origin_fullPlaneArm_eq_radius hl];exact (arms L hl hi).2
  · intro L hl hi;rw [←origin_fullPlaneArm_eq_radius hl];exact (arms L hl hi).1
  · intro t ht size z
    rw [←quarter_circuit_eq,measureReal_closedCircuit]
    exact shut.open_circuit hm z (by omega) (by omega : 20≤J) (by omega)
  · exact (min_le_left _ _).trans (closed_blocker_from_window shut hm s0 (by omega : 6≤J) (by omega))
  · intro t ht ht80 big tr
    exact prepared_from_window openW hm hJ (by omega) ht80 ht big (canonicalCrossing tr) (spacedStripColumns ht big)
#print axioms fisher_from_two_strips
end KiwiLean.R404.Triangular.OrdinaryArms
