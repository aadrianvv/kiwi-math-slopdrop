import KiwiLean.R404.Dec23GPSGuardedPatchWalk
import KiwiLean.R404.Dec23GPSChartPatchSelection
import KiwiLean.R404.Dec23GPSCenterPath

/-! The finite-chart truth table lies between an actual closed-hex crossing
and the physically buffered crossing on the very same configuration; no
continuum theorem in a curved or multiply connected domain is used. -/
noncomputable section
open Real Set Metric Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSQuad GPSNetwork GPSNetwork.Overlap GPSNetwork.Grid

theorem gate_gap {R τ r:ℝ} (rp:0<R) (Q:Quad Plane) (sep:Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    {h:ℕ} (size:τ+8*(h:ℝ)/R≤r) {x y:Site} (a:x∈sideGate R τ Q false) (b:y∈sideGate R τ Q true):
    4*h≤latticeDist x y:=by
  by_contra! near
  obtain ⟨west,W,gap⟩:=mem_thickening_iff.mp a
  obtain ⟨east,E,width⟩:=mem_thickening_iff.mp b
  have radix:dist (scaled R y) (scaled R x)≤2*(latticeDist x y:ℝ)/R:=by
    rw [dist_scaled_eq rp];exact div_le_div_of_nonneg_right (euclideanRadius_le_two_siteRadius _) rp.le
  have z:(latticeDist x y:ℝ)≤4*(h:ℝ):=by exact_mod_cast near.le
  have t:dist (scaled R y) (scaled R x)≤8*(h:ℝ)/R:=
    radix.trans (div_le_div_of_nonneg_right (by linarith only [z]) rp.le)
  have ok:τ≤r:=(le_add_of_nonneg_right (show 0≤8*(h:ℝ)/R by positivity)).trans size
  exact disjoint_left.mp sep (mem_thickening_iff.mpr ⟨west,W,(dist_triangle _ (scaled R x) _).trans_lt (by linarith only [t,gap,size])⟩)
    (mem_thickening_iff.mpr ⟨east,E,width.trans_le ok⟩)

theorem chart_guard {R a r η τ:ℝ} (rp:0<R) (ep:0<η) (Q:Quad Plane) (w:Config)
    (mesh:(4/3:ℝ)/R<a) (ends:(2/3:ℝ)/R<τ) (gates:τ≤r)
    (frameSize:a+‖layout‖*(6*η)+(2/3:ℝ)/R≤r)
    {h:ℕ} (pos:0<h) (step:(h+1:ℝ)<η*R)
    (spacing:∀x∈sideGate R τ Q false,∀y∈sideGate R τ Q true,4*h≤latticeDist x y)
    (large:Set Site→Prop) (observe:∀C,wide h C→large C):
    let G:=reports (openSites w) (sideGate R τ Q) (fun j=>axialMesh R ⁻¹' chartPatch η a (rectangle Q) j) large
    (crossed (region R w) Q→G) ∧ (G→almostCrossed (region R w) r Q):=by
  intro G
  let V:=openSites w∩frame R a Q;let O:=openSites w∩frame R r Q
  let P:=fun j=>axialMesh R ⁻¹' chartPatch η a (rectangle Q) j
  let pick:=fun z=>address η (axialMesh R z)
  have layer:=guarded_components V (openSites w) O (sideGate R τ Q) P pick inter_subset_left
    (fun j z h=>⟨h.1,patch_safe rp frameSize (rectangle Q) j h.2⟩) h pos
    (fun z hz k near=>selected_cover rp ep step (rectangle Q) z (hz.2 (center_mem_tile _ _)) near.2)
    false true spacing large observe
  constructor
  · intro yes
    obtain ⟨x,xx,y,yy,walk⟩:=discrete_of_crossed rp mesh Q w yes
    apply layer.1;refine ⟨x,walk.1,?_⟩
    intro b;cases b with
    | false=>exact ⟨x,true_tile_gate rp ends Q false xx,Walk.refl walk.1⟩
    | true=>exact ⟨y,true_tile_gate rp ends Q true yy,walk⟩
  · intro report
    obtain ⟨_,_,reaches⟩:=layer.2 report
    obtain ⟨x,hx,L⟩:=reaches false;obtain ⟨y,hy,H⟩:=reaches true
    exact centers_to_almost rp gates Q w hx hy (L.symm.trans H)

#print axioms gate_gap
#print axioms chart_guard
end KiwiLean.R404.Triangular.GPSPlane
