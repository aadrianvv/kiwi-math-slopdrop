import KiwiLean.R404.Dec25CorridorRectangularSlots
import KiwiLean.R404.Dec25CorridorElbowSlotsGap
import KiwiLean.R404.Dec25CorridorElbowRowLabels

/-! A true latched elbow needs no independence and no crossing-law
comparison for its introduced gates. At any fixed coarsening its entire
Boolean query panel is determined asymptotically by the unmarked
component laws on its two straight rectangles. Remaining fit hypotheses
in this interface concern only deterministic integer ports and scales. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

def ReadablePort (R:ℕ→ℝ)(P D:ℕ→Rect):Prop:=
  (∃a h:ℝ×ℝ,PortLimit R P a h) ∧ StableClip P D

private theorem slot_ends {I:Type*}(R:ℕ→ℝ)(D:ℕ→Bool→Rect)(P Q:ℕ→Rect)(V:ℕ→I→Rect)
    (side:I→Bool)(A:I→Prop)(p:∀b,ReadablePort R P (fun n=>D n b))(q:∀b,ReadablePort R Q (fun n=>D n b))
    (gate:∀i,A i→∀b,ReadablePort R (fun n=>V n i) (fun n=>D n b)):
    ∀j:Slot I,usedSlot A side j→∀b,ReadablePort R (fun n=>selectPort b (P n) (Q n) (V n) j) (fun n=>D n (childSide side j)):=by
  rintro (v|i|i|⟨i,j⟩) u b
  · cases b; exact q _; exact p _
  · cases b; exact gate i u _;exact p _
  · cases b;exact q _;exact gate i u _
  cases b;exact gate j u.2.2 _;exact gate i u.2.1 _

theorem elbow_panel_from_components {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (U:ℕ→Rect)(c:ℕ→Site)(q:Quadrant)(P Q:ℕ→Rect)(T:ℕ→Bool→Finset ℤ)(base:ℕ→Bool→ℤ)
    (r h H d:ℕ→ℕ)(N:ℕ)(col:Bool){g:ℝ}(gp:0<g)
    (rates:∀ᶠ n in atTop,r n+d n≤h n+1 ∧ d n≤2*H n ∧ g≤(d n:ℝ)/R n)
    (grow:Tendsto r atTop atTop)
    (frame:∀ᶠ n in atTop,ElbowFrame (U n) (c n) q (T n) (base n) (r n) (h n) (H n) N (P n).sites (Q n).sites)
    (fd:∀ᶠ n in atTop,∀b,FixedBy (T n false) (T n true) (elbowRect (U n) (c n) q b).sites)
    (L M:Bool→ℝ×ℝ)(dl:∀b,PortLimit R (fun n=>elbowRect (U n) (c n) q b) (L b) (M b))
    (A:Bool×Fin N→Prop)
    (st:∀ᶠ n in atTop,∀i,crossActive (elbowLevels (c n) q (3*(h n+1))) (base n) (r n) (r n+(h n+1)+2)
      (elbowExtra (T n) (c n) q (3*(h n+1))) (elbowBaseDomain (U n) (c n) q) i↔A i)
    (pc:∀b,ReadablePort R P (fun n=>elbowRect (U n) (c n) q b))
    (qc:∀b,ReadablePort R Q (fun n=>elbowRect (U n) (c n) q b))
    (gc:∀i:Bool×Fin N,A i→∀b,ReadablePort R
      (fun n=>Rect.box (crossCenter (elbowLevels (c n) q (3*(h n+1))) (base n) (r n) i) (r n))
      (fun n=>elbowRect (U n) (c n) q b))
    (cck:∀b o,aboutKernel o (L b) (M b)→FixedRectComponents μ F R o (L b) (M b) col ((g/2)/8)):
    ∀j:Slot (Bool×Fin N),eventCauchy μ (fun n=>{x|elbowBits (U n) (c n) q (T n) (base n)
      (r n) (h n) (3*(h n+1)) N (P n).sites (Q n).sites col (F n x) j=true}):=by
  let V:=fun n (i:Bool×Fin N)=>Rect.box (crossCenter (elbowLevels (c n) q (3*(h n+1))) (base n) (r n) i) (r n)
  let D:=fun n b=>elbowRect (U n) (c n) q b
  let active (n:ℕ)(i:Bool×Fin N):Prop:=crossActive (elbowLevels (c n) q (3*(h n+1))) (base n) (r n) (r n+(h n+1)+2)
      (elbowExtra (T n) (c n) q (3*(h n+1))) (elbowBaseDomain (U n) (c n) q) i
  have vanish:Tendsto (fun n=>(1/2:ℝ)^(r n+1)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp
      (tendsto_atTop_mono (fun n=>Nat.le_succ (r n)) grow)
  have cone:=rectangular_slots μ F mp R rp inf D P Q V Prod.fst active A st col gp vanish L M dl
    (slot_ends R D P Q V Prod.fst A pc qc gc) (cck:=cck)
  suffices dichotomy:∀ᶠ n in atTop,∀j:Slot (Bool×Fin N),usedSlot (active n) Prod.fst j→
      let S:=(D n (childSide Prod.fst j)).sites
      let X:=childLeft (P n).sites (fun i=>(V n i).sites) j
      let Y:=childRight (Q n).sites (fun i=>(V n i).sites) j
      (∀a∈X∩S,∀b∈Y∩S,g<(latticeDist a b:ℝ)/R n) ∨ (siteLaw critical).real (colourCross S X Y col)ᶜ≤(1/2:ℝ)^(r n+1) by
    intro j
    simpa only [elbowBits,D,V,active,Rect.box_sites,sameColour_sites] using cone dichotomy j
  filter_upwards [frame,fd,rates] with n f loc scale j uj
  have alt:=elbow_slots_gap f loc scale.2.1 scale.1 j uj
  rcases alt with sep|hit
  · left
    intro x hx y hy
    apply scale.2.2.trans_lt
    apply (div_lt_div_iff_of_pos_right (rp n)).mpr
    exact_mod_cast sep x (by simpa only [V,Rect.box_sites,D] using hx) y (by simpa only [V,Rect.box_sites,D] using hy)
  right;simpa only [V,Rect.box_sites,D] using hit col

#print axioms elbow_panel_from_components
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
