import KiwiLean.R404.Dec25CorridorConcreteElbowChildren
import KiwiLean.R404.Dec25CorridorRectangleWallCatalog
import KiwiLean.R404.Dec25CorridorElbowCauchy

/-! A true one-reflex axial room inherits its ordinary near-mesh
connectivity law from fixed rectangular, unmarked cluster bags. The real
RSW/four-arm error is summed BEFORE taking the fine-mesh limit; there
is no convergence hypothesis for moving ports, L-shaped clusters, or
an individual entry of the discrete gate matrix. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open ArmMenger
open scoped Topology Classical

theorem elbow_from_fixed_rectangles {Ω:Type}[MeasurableSpace Ω] (μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (U P Q:ℕ→Rect)(c:ℕ→Site)(z:ℝ×ℝ)(q:Quadrant)(color:Bool)
    (cx:Tendsto (fun n=>((c n).1:ℝ)/R n) atTop (𝓝 z.1))
    (cy:Tendsto (fun n=>((c n).2:ℝ)/R n) atTop (𝓝 z.2))
    (lo hi:ℝ×ℝ)(du:PortLimit R U lo hi)
    (pc:∀b,ReadablePort R P (fun n=>elbowRect (U n) (c n) q b))
    (qc:∀b,ReadablePort R Q (fun n=>elbowRect (U n) (c n) q b))
    {B K:ℝ}(bp:0<B)(kp:0≤K)
    (sep:∀ᶠ n in atTop,∀p∈(P n).sites,∀w∈(Q n).sites,2*B<(latticeDist p w:ℝ)/R n)
    (shell:∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u|shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ))
    (cck:∀(b:Bool)(L M o:ℝ×ℝ)(e:ℝ),PortLimit R (fun n=>elbowRect (U n) (c n) q b) L M →
      0<e → aboutKernel o L M → FixedRectComponents μ F R o L M color e):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (elbowBaseDomain (U n) (c n) q) (P n).sites (Q n).sites color):=by
  let D:=fun n b=>elbowRect (U n) (c n) q b
  let Mdl:=fun (n:ℕ)(i:Bool ⊕ Bool)=>match i with | .inl b=>D n b | .inr b=>if b then Q n else P n
  obtain ⟨pl,pu,plim⟩:=(pc false).1
  obtain ⟨ql,qu,qlim⟩:=(qc false).1
  choose L M lim using elbow_rectangle_limits R rp inf U c du cx cy q
  let low:=fun i:Bool ⊕ Bool=>match i with | .inl b=>L b | .inr b=>if b then ql else pl
  let high:=fun i:Bool ⊕ Bool=>match i with | .inl b=>M b | .inr b=>if b then qu else pu
  have limits(i:Bool ⊕ Bool): PortLimit R (fun n=>Mdl n i) (low i) (high i):=by
    rcases i with b|b
    · exact lim b
    cases b
    · exact plim
    exact qlim
  let I:Bool→Type:=fun _=>(Bool ⊕ Bool)×Bool
  let levels:=fun (n:ℕ)(e:Bool)(j:I e)=>rectWall (Mdl n j.1) e j.2
  let val:=fun (e:Bool)(j:I e)=>rectWallLimit (low j.1) (high j.1) e j.2
  have lev(e)(j:I e):Tendsto (fun n=>(levels n e j:ℝ)/R n) atTop (𝓝 (val e j)):=
    wall_scaled R inf _ (limits j.1) e j.2
  let T:=fun n e=>Finset.univ.image (levels n e)
  have fD(n)(b:Bool):FixedBy (T n false) (T n true) (D n b).sites:=catalog_fixed (Mdl n) (.inl b)
  have fix(n:ℕ):FixedBy (T n false) (T n true) (elbowBaseDomain (U n) (c n) q) ∧
        FixedBy (T n false) (T n true) (P n).sites ∧ FixedBy (T n false) (T n true) (Q n).sites:=by
    have both:(D n false).sites∪(D n true).sites=elbowBaseDomain (U n) (c n) q:=by
      simp only [D,elbow_rect_sites,elbowBaseDomain,Set.inter_union_distrib_left]
    rw [←both]
    exact ⟨(fD n false).union (fD n true),catalog_fixed (Mdl n) (.inr false),catalog_fixed (Mdl n) (.inr true)⟩
  let Z:=fun b=>realAxis b z
  have cvs(b:Bool):Tendsto (fun n=>(axisCoord b (c n):ℝ)/R n) atTop (𝓝 (Z b)):=by
    cases b
    · exact cx
    exact cy
  obtain ⟨a,b,room⟩:=bounded_moving_rectangle R rp U du
  obtain ⟨p,hp,phase⟩:=phase_for_children val L M Z q (a-3) (a-2) (by linarith)
  obtain ⟨A,aw⟩:=exists_nat_gt (b-p)
  have width:b<(p+1)-1+(A:ℝ):=by linarith
  have bound:∀ᶠ n in atTop,∀e w,w∈(U n).sites→p+1≤(axisCoord e w:ℝ)/R n ∧ (axisCoord e w:ℝ)/R n≤b:=by
    filter_upwards [room] with n ok e w hw
    exact ⟨(show p+1≤a by linarith only [hp.2]).trans (ok e w hw).1,(ok e w hw).2⟩
  have frames:=cofinal_elbow_frames R rp inf U c Z q (fun n=>(P n).sites) (fun n=>(Q n).sites)
      levels val lev cvs (a:=p+1) (b:=b) bp A width (Eventually.of_forall fix) bound sep
  rw [add_sub_cancel_right] at frames
  have kids:=concrete_elbow_children μ F mp R rp inf U P Q c Z q color cvs levels val lev L M lim pc qc
    A p B bp phase (Eventually.of_forall fD) frames (fun b o e ep kernel=>cck b (L b) (M b) o e (lim b) ep kernel)
  let Y:=Fintype.card ((Bool ⊕ Bool)×Bool)+2
  have card(n:ℕ)(b:Bool):(T n b).card≤Fintype.card ((Bool ⊕ Bool)×Bool):=
    Finset.card_image_le.trans (by simp only [Finset.card_univ];rfl)
  have sz:∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,(T n false).card+(T n true).card+3≤2*Y:=
    .of_forall fun _=>.of_forall fun n=>by have x:=card n false;have y:=card n true;dsimp only [Y];omega
  have result:=elbow_cauchy_from_rectangles (μ:=μ) kp shell F mp R rp inf U c q (fun n=>(P n).sites)
    (fun n=>(Q n).sites) color A Y bp (fun _ n _=>⌊p*R n⌋) (fun _=>T) sz frames kids
  simpa only [colourCross,Set.preimage_ofPred_eq,sameColour_sites] using result

#print axioms elbow_from_fixed_rectangles
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

