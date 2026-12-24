import KiwiLean.R404.Dec23MicroscopicClusterArea
import KiwiLean.R404.Dec23CrowdedComponentPrice

/-! A true cluster's mass can be read from *critical* component areas near its moving unweighted support, up to three explicit label events. The estimate works for both nearcritical signs and does not assume that deleting sites can only merge components. A crowder is always paid by a literal pair of disjoint open annular crossings. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def thresholdBoard (frame:Set Site) (p:Icc (0:ℝ) 1) (v:ArmLabels):Set Site:=
  openSites (shortcutThresholdConfig p v)∩frame

def sitePiece (U:Set Site) (a:Site):Set Site:={z|Walk U a z}

def pieceSpans (U:Set Site)(x:Site)(r:ℝ):Prop:=
  ∃a∈sitePiece U x,∃b∈sitePiece U x,r≤dist (equilateral a) (equilateral b)

def meetsAxialCell (U:Set Site)(x z:Site)(s:ℕ):Prop:=∃y∈sitePiece U x,y∈boxAround z (s-1)

/-- This uses precisely the area of each qualifying critical component restricted to the small neighborhood of a target moving component. -/
def oldAreaSelector (frame:Set Site)(p:Icc (0:ℝ) 1)(v:ArmLabels)(x z:Site)(r:ℝ)(s:ℕ):Prop:=
  pieceSpans (thresholdBoard frame critical v) z r ∧ meetsAxialCell (thresholdBoard frame p v) x z s

def cellBuffer (frame:Set Site)(z:Site)(r:ℝ):Prop:=∀u:Site,euclideanRadius u<r+1→z+u∈frame

private theorem equilateral_translation_distance (x u:Site):
    dist (equilateral x) (equilateral (x+u))=euclideanRadius u:=by
  rw [dist_comm,dist_eq_norm,equilateral_add,add_sub_cancel_left,euclideanRadius]

theorem flag_has_frame_path {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{r:ℝ}
    (rp:0<r) (buf:cellBuffer frame z r) (flag:v∈siteArmFlag p r z):
    ∃y,Walk (thresholdBoard frame p v) z y ∧ r≤dist (equilateral z) (equilateral y):=by
  obtain ⟨y,ry,_,w⟩:=(euclideanArm_iff_bounded_first_exit rp).mp flag
  refine ⟨z+y,?_,by rwa [equilateral_translation_distance]⟩
  have P:=w.add_left z (V:=thresholdBoard frame p v) (fun u hu=>⟨hu.1,buf u hu.2⟩)
  simpa only [add_zero] using P

theorem flag_of_spanning_piece {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{r:ℝ}
    (H:pieceSpans (thresholdBoard frame p v) z (2*r)):
    v∈siteArmFlag p r z:=by
  obtain ⟨a,A,b,B,dist⟩:=H
  exact component_passes_local_arm inter_subset_left A B (Walk.refl A.1) dist

theorem point_to_axial_radius {z y:Site}:dist (equilateral z) (equilateral y)≤2*(latticeDist z y:ℝ):=by
  have E:z+(-z+y)=y:=by abel
  have e1:dist (equilateral z) (equilateral y)=euclideanRadius (-z+y):=by
    calc _ = dist (equilateral z) (equilateral (z+(-z+y))):=by rw [E]
         _ = _ := equilateral_translation_distance _ _
  have e2:latticeDist 0 (-z+y)=latticeDist z y:=by simpa only [neg_add_cancel] using latticeDist_add_left (-z) z y
  rw [e1,←e2]
  exact euclideanRadius_le_two_latticeDist_zero _

theorem large_piece_escapes_cell {U:Set Site}{x z:Site}{t:ℕ}{r:ℝ}
    (large:pieceSpans U x (2*r))(room:2*(t:ℝ)<r):∃b∈sitePiece U x,b∉boxAround z t:=by
  obtain ⟨a,A,b,B,diam⟩:=large
  by_contra! h
  have ca:latticeDist z a≤t:=h a A
  have cb:latticeDist z b≤t:=h b B
  have A':(latticeDist z a:ℝ)≤t:=by exact_mod_cast ca
  have B':(latticeDist z b:ℝ)≤t:=by exact_mod_cast cb
  have u:=@point_to_axial_radius z a
  have v:=@point_to_axial_radius z b
  have T:=dist_triangle (equilateral a) (equilateral z) (equilateral b)
  rw [dist_comm (equilateral a) (equilateral z)] at T
  linarith only [diam,room,A',B',u,v,T]

/-- Random choice of the observed macroscopic cluster is allowed. Only its actual span, the inner observation margin, and the comparison of the *three deterministic scales* are required. -/
theorem signed_sector_area_sandwich {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{x z:Site}
    {s t:ℕ}{r:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:cellBuffer frame z r)(large:pieceSpans (thresholdBoard frame p v) x (2*r)):
    (z∈sitePiece (thresholdBoard frame p v) x ∧ ¬oldAreaSelector frame p v x z r s →
       v∈flippedArmFlag p critical r z) ∧
    (oldAreaSelector frame p v x z r s ∧ z∉sitePiece (thresholdBoard frame p v) x →
       v∈flippedArmFlag p critical (r/2) z ∨ shortcutThresholdConfig p v∈fullPlaneArm z (s-1)∩twinOpenAnnulus z s t):=by
  let U:=thresholdBoard frame p v
  have rp:0<r:=lt_of_le_of_lt (by positivity:0≤4*(t:ℝ)) room
  have half:0<r/2:=half_pos rp
  constructor
  · rintro ⟨inC,miss⟩
    obtain ⟨a,A,b,B,dist⟩:=large
    have old:v∉siteArmFlag critical r z:=by
      intro yes
      obtain ⟨w,W,far⟩:=flag_has_frame_path rp buf yes
      exact miss ⟨⟨z,Walk.refl W.1,w,W,far⟩,z,inC,by simp [boxAround,latticeDist_self]⟩
    exact (Set.mem_symmDiff.mpr (Or.inl ⟨component_passes_local_arm inter_subset_left A B inC dist,old⟩))
  · rintro ⟨⟨seen,⟨y,Y,near⟩⟩,notC⟩
    have pc:v∈siteArmFlag critical (r/2) z:=flag_of_spanning_piece (by rwa [show 2*(r/2)=r by ring])
    by_cases q:v∈siteArmFlag p (r/2) z
    · right
      have buf':cellBuffer frame z (r/2):=fun u h=>buf u (by linarith only [h,rp])
      obtain ⟨a,A,far⟩:=flag_has_frame_path half buf' q
      have oo:a∉boxAround z t:=by
        intro h
        have le:(latticeDist z a:ℝ)≤t:=by exact_mod_cast (show latticeDist z a≤t from h)
        have H:=@point_to_axial_radius z a
        linarith only [H,far,room,le]
      obtain ⟨w,W,ww⟩:=large_piece_escapes_cell (z:=z) large (by linarith only [room,rp])
      have neq:¬Walk U z y:=fun hit=>notC (Y.trans hit.symm)
      exact false_component_pays_twice inter_subset_left sp st near A (Y.symm.trans W) oo ww neq
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨pc,q⟩))

#print axioms flag_has_frame_path
#print axioms signed_sector_area_sandwich
end KiwiLean.R404.Triangular.RecordCross
end
