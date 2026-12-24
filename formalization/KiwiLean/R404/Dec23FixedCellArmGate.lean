import KiwiLean.R404.Dec23SignedAreaSelector
import KiwiLean.R404.TriangularReservoirResampling

/-! A deterministic-cell one-arm counting measure, rather than a hypothesized nearcritical cluster-area law or a matching of all old critical clusters. The counted old sites are linked to the *inner vertex boundary* of one fixed enlarged cell. This is the finite lattice gate in GPS Thm 5.1 / CCK (21), Thm 4.19. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def firstRimGate (D:Set Site)(v:ArmLabels)(z:Site):Prop:=
  ∃u v':Site,Walk (thresholdBoard D critical v) z u ∧ adjacent u v' ∧ v'∉D

/-- Only geometric inclusions of the fixed cell and its rim are required, not their probabilities or any approximate conditional law. -/
theorem firstRimGate_between_flags {D:Set Site}{z:Site}{r:ℝ}{v:ArmLabels}
    (rp:0<r)(start:z∈D)
    (wide:∀u∈D,dist (equilateral z) (equilateral u)<r)
    (narrow:∀u∈D,∀w:Site,adjacent u w → w∉D → r/2≤dist (equilateral z) (equilateral u)):
    (v∈siteArmFlag critical r z → firstRimGate D v z) ∧
    (firstRimGate D v z→v∈siteArmFlag critical (r/2) z):=by
  constructor
  · intro flag
    have B:cellBuffer univ z r:=fun _ _=>mem_univ _
    obtain ⟨y,path,far⟩:=flag_has_frame_path rp B flag
    have P:Walk (openSites (shortcutThresholdConfig critical v)) z y:=path.mono inter_subset_left
    rcases P.stay_or_first_exit start with inside|⟨u,w,uPath,uw,_wo,wd⟩
    · exact (far.not_gt (wide y inside.target_mem.2)).elim
    · exact ⟨u,w,uPath,uw,wd⟩
  · rintro ⟨u,w,P,adj,out⟩
    exact flag_of_path_to_distance (P.mono inter_subset_left) (narrow u P.target_mem.2 w adj out)

/-- Only the gate sandwich is used, not old cluster labels, old supports, or a separately assumed law of full old areas. Thus the fixed-box one-arm measures of the ordinary critical quad configuration suffice. -/
theorem two_sign_gate_assignment {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{x z:Site}
    {s t:ℕ}{r:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:cellBuffer frame z r)(large:pieceSpans (thresholdBoard frame p v) x (2*r))
    {G:Prop}(old:(v∈siteArmFlag critical r z→G) ∧ (G→v∈siteArmFlag critical (r/2) z)):
    (z∈sitePiece (thresholdBoard frame p v) x ∧ ¬(G∧meetsAxialCell (thresholdBoard frame p v) x z s) →
       v∈flippedArmFlag p critical r z) ∧
    ((G∧meetsAxialCell (thresholdBoard frame p v) x z s) ∧ z∉sitePiece (thresholdBoard frame p v) x →
       v∈flippedArmFlag p critical (r/2) z ∨ shortcutThresholdConfig p v∈fullPlaneArm z (s-1)∩twinOpenAnnulus z s t):=by
  have rp:0<r:=lt_of_le_of_lt (by positivity:0≤4*(t:ℝ)) room
  constructor
  · rintro ⟨inC,miss⟩
    obtain ⟨a,A,b,B,dist⟩:=large
    have near:meetsAxialCell (thresholdBoard frame p v) x z s:=⟨z,inC,by simp [boxAround,latticeDist_self]⟩
    exact Set.mem_symmDiff.mpr (Or.inl ⟨component_passes_local_arm inter_subset_left A B inC dist,fun yes=>miss ⟨old.1 yes,near⟩⟩)
  · rintro ⟨⟨seen,y,Y,near⟩,notC⟩
    have pc:=old.2 seen
    by_cases q:v∈siteArmFlag p (r/2) z
    · right
      have buf':cellBuffer frame z (r/2):=fun u h=>buf u (by linarith only [h,rp])
      obtain ⟨a,A,far⟩:=flag_has_frame_path (half_pos rp) buf' q
      have oo:a∉boxAround z t:=by
        intro h
        have le:(latticeDist z a:ℝ)≤t:=by exact_mod_cast (show latticeDist z a≤t from h)
        have H:=@point_to_axial_radius z a
        linarith only [H,far,room,le]
      obtain ⟨w,W,ww⟩:=large_piece_escapes_cell (z:=z) large (by linarith only [room,rp])
      exact false_component_pays_twice inter_subset_left sp st near A (Y.symm.trans W) oo ww (fun hit=>notC (Y.trans hit.symm))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨pc,q⟩))

#print axioms firstRimGate_between_flags
#print axioms two_sign_gate_assignment
end KiwiLean.R404.Triangular.RecordCross
end
