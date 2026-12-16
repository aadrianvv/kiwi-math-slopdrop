import KiwiLean.R398.MirrorWires

/-! The symmetric irregular Hex experiment has probability at
least one half of a white attachment, uniformly in the chosen
crosscut. It uses actual finite triangular faces and handles
both possible colors at each fixed seam site. -/

namespace KiwiLean.R404.Triangular.RectangleCrossing.MirrorFrame

open Set Relation Function MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {s : ℕ} (M : MirrorFrame s)

def fromWire : Set Site :=
  {z | (z.1=M.xL ∧ z.2 ≤ M.yL) ∨ (z.1 ≤ M.seam ∧ skewHeight z ≤ M.lo+1)}

def goalWire : Set Site :=
  {z | (z.1=M.xR ∧ M.yR < z.2) ∨ (M.seam ≤ z.1 ∧ M.hi-1 ≤ skewHeight z)}

def paintedOpen (ω : Config) : Set Site := {z | M.paint ω z = true}

def trial (ω : Config) : Prop :=
  ∃ x ∈ M.fromWire, ∃ y ∈ M.goalWire, Walk (M.paintedOpen ω ∩ M.sites) x y

def dualBits (ω : Config) : Config := reflectSkewConfig M.seam (R398.flipColors ω)

private def seed : CutEdge := vEdge M.xL M.yL

private theorem seed_parity : hexParity M.faces M.seed = 1 := by
  apply (skew_vertical_odd (l := M.xL) (r := M.xR) (lo := M.lo) (hi := M.hi) (i := M.xL)
    (j := M.yL) (by have := M.xL_lt_l; have := M.l_seam_r; have := M.r_lt_xR; omega)).mpr
  have B := M.left_height
  have e : M.xL=M.l-1 := rfl
  exact ⟨by omega,by omega,Or.inl rfl⟩

private theorem seed_in_edges : M.seed ∈ hexEdges M.faces := by
  by_contra hn
  have H : M.faces.filter (fun c => M.seed ∈ hexFaceEdges c) = ∅ := by
    ext c
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨hc,he⟩
    exact hn (Finset.mem_biUnion.mpr ⟨c,hc,he⟩)
  have e := M.seed_parity
  rw [hexParity,H,Finset.card_empty,Nat.cast_zero] at e
  exact zero_ne_one e

private theorem seed_open (ω : Config) : cutEdgeStart M.seed ∈ M.paintedOpen ω :=
  M.paint_left_true rfl le_rfl

private theorem seed_closed (ω : Config) : cutEdgeEnd M.seed ∉ M.paintedOpen ω := by
  intro h
  have hc : M.paint ω (cutEdgeEnd M.seed) = false :=
    M.paint_left_false rfl (by change M.yL < M.yL+1; omega)
  exact Bool.false_ne_true (hc.symm.trans h)

private theorem seed_black_from (ω : Config) : cutOutside (M.paintedOpen ω)ᶜ M.seed ∈ M.fromWire := by
  unfold cutOutside
  rw [ite_eq_right (fun h => h (M.seed_open ω))]
  exact Or.inl ⟨rfl,le_rfl⟩

private theorem seed_white_to (ω : Config) : M.reflect (cutOutside (M.paintedOpen ω) M.seed) ∈ M.goalWire := by
  unfold cutOutside
  rw [ite_eq_left (M.seed_open ω)]
  apply Or.inl
  have hx : (cutEdgeEnd M.seed).1=M.xL := rfl
  have hy : (cutEdgeEnd M.seed).2=M.yL+1 := rfl
  rw [M.reflect_u,M.reflect_v,hx,hy,M.xL_reflect]
  refine ⟨rfl,?_⟩
  dsimp [yR]
  omega

private theorem edgeEnds_in_sites {e : CutEdge} (he : e ∈ hexEdges M.faces) :
    cutEdgeStart e ∈ M.sites ∧ cutEdgeEnd e ∈ M.sites := by
  have E := hexEdgeEndpoints_mem_sites he
  exact ⟨hexSites_skewHexFaces_subset _ _ _ _ E.1,hexSites_skewHexFaces_subset _ _ _ _ E.2⟩

private theorem cut_on_roof {e : CutEdge} {ω : Config} (he : e ∈ hexEdges M.faces)
    (cut : isCutEdge (M.paintedOpen ω) e)
    (h₁ : M.hi-1 ≤ skewHeight (cutEdgeStart e)) (h₂ : M.hi-1 ≤ skewHeight (cutEdgeEnd e)) :
    cutOutside (M.paintedOpen ω)ᶜ e ∈ M.goalWire := by
  let z := cutOutside (M.paintedOpen ω)ᶜ e
  have op : M.paint ω z = true :=
    not_not.mp (cutOutside_notMem _ ((isCutEdge_compl _ _).mpr cut))
  have hz : z ∈ M.sites ∧ M.hi-1 ≤ skewHeight z := by
    have H := M.edgeEnds_in_sites he
    dsimp only [z]
    rcases cutOutside_mem_endpoints (M.paintedOpen ω)ᶜ e with hh|hh
    · rw [hh]; exact ⟨H.1,h₁⟩
    · rw [hh]; exact ⟨H.2,h₂⟩
  have right : M.seam ≤ z.1 := by
    by_contra! h
    exact Bool.false_ne_true ((M.paint_roof_left hz.1.1 h hz.2).symm.trans op)
  exact Or.inr ⟨right,hz.2⟩

private theorem cut_on_floor {e : CutEdge} {ω : Config} (he : e ∈ hexEdges M.faces)
    (cut : isCutEdge (M.paintedOpen ω) e)
    (h₁ : skewHeight (cutEdgeStart e) ≤ M.lo+1) (h₂ : skewHeight (cutEdgeEnd e) ≤ M.lo+1) :
    M.reflect (cutOutside (M.paintedOpen ω) e) ∈ M.fromWire := by
  let z := cutOutside (M.paintedOpen ω) e
  have cl : M.paint ω z ≠ true := cutOutside_notMem _ cut
  have hz : z ∈ M.sites ∧ skewHeight z ≤ M.lo+1 := by
    have H := M.edgeEnds_in_sites he
    dsimp only [z]
    rcases cutOutside_mem_endpoints (M.paintedOpen ω) e with hh|hh
    · rw [hh]; exact ⟨H.1,h₁⟩
    · rw [hh]; exact ⟨H.2,h₂⟩
  have right : M.seam ≤ z.1 := by
    by_contra! h
    exact cl (M.paint_floor_left hz.1.1 h hz.2)
  change M.reflect z ∈ M.fromWire
  exact Or.inr ⟨by rw [M.reflect_u]; omega,by rw [M.reflect_height]; exact hz.2⟩

private theorem classify_boundary {e : CutEdge} {ω : Config} (he : e ∈ hexEdges M.faces)
    (ne : e ≠ M.seed) (par : hexParity M.faces e = 1) (cut : isCutEdge (M.paintedOpen ω) e) :
    cutOutside (M.paintedOpen ω)ᶜ e ∈ M.goalWire ∨ M.reflect (cutOutside (M.paintedOpen ω) e) ∈ M.fromWire := by
  obtain ⟨i,j,a⟩ := e
  have hm := M.band_room
  cases a
  · have H := (skew_horizontal_odd (l := M.xL) (r := M.xR) (lo := M.lo) (hi := M.hi)
      (by omega : M.lo+2 ≤ M.hi)).mp par
    rcases H.2.2 with bot|top
    · exact Or.inr (M.cut_on_floor he cut
        (by change i + 2*j ≤ M.lo+1; omega) (by change i + 1 + 2*j ≤ M.lo+1; omega))
    · exact Or.inl (M.cut_on_roof he cut
        (by change M.hi-1 ≤ i + 2*j; omega) (by change M.hi-1 ≤ i + 1 + 2*j; omega))
  · have H := (skew_vertical_odd (l := M.xL) (r := M.xR) (lo := M.lo) (hi := M.hi)
      (by have := M.xL_lt_l; have := M.l_seam_r; have := M.r_lt_xR; omega)).mp par
    rcases H.2.2 with e|e
    · subst i
      have jneq : j ≠ M.yL := fun h => ne (by rw [h]; rfl)
      have hcut := (isCutEdge_iff _ _).mp cut
      exfalso
      apply hcut
      change M.paint ω (M.xL,j)=true ↔ M.paint ω (M.xL,j + 1)=true
      by_cases hj : j < M.yL
      · rw [M.paint_left_true rfl hj.le,M.paint_left_true rfl (by omega)]
      · rw [M.paint_left_false rfl (by omega),M.paint_left_false rfl (by omega)]
    · subst i
      let z := cutOutside (M.paintedOpen ω)ᶜ (vEdge M.xR j)
      have op : M.paint ω z = true := not_not.mp (cutOutside_notMem _ ((isCutEdge_compl _ _).mpr cut))
      have zx : z.1=M.xR := by
        dsimp only [z]
        rcases cutOutside_mem_endpoints (M.paintedOpen ω)ᶜ (vEdge M.xR j) with hh|hh
        · rw [hh]; rfl
        · rw [hh]; rfl
      have zy : M.yR < z.2 := by
        by_contra! h
        exact Bool.false_ne_true ((M.paint_right_false zx h).symm.trans op)
      exact Or.inl (Or.inl ⟨zx,zy⟩)
  · have H := (skew_diagonal_odd (l := M.xL) (r := M.xR) (lo := M.lo) (hi := M.hi)
      (by omega : M.lo+2 ≤ M.hi)).mp par
    rcases H.2.2 with bot|top
    · exact Or.inr (M.cut_on_floor he cut
        (by change i + 2*(j + 1) ≤ M.lo+1; omega) (by change i + 1 + 2*j ≤ M.lo+1; omega))
    · exact Or.inl (M.cut_on_roof he cut
        (by change M.hi-1 ≤ i + 2*(j + 1); omega) (by change M.hi-1 ≤ i + 1 + 2*j; omega))

theorem trial_or_dual_trial (ω : Config) : M.trial ω ∨ M.trial (M.dualBits ω) := by
  let A := M.paintedOpen ω
  have cut : isCutEdge A M.seed := Or.inl ⟨M.seed_open ω,M.seed_closed ω⟩
  obtain ⟨e,he,hne,par,cut',path⟩ := hexInterface_other_boundary M.seed_in_edges M.seed_parity cut
  have ends := M.classify_boundary he hne par cut'
  have sub : hexSites M.faces ⊆ M.sites := hexSites_skewHexFaces_subset _ _ _ _
  rcases ends with h|h
  · refine Or.inl ⟨_,M.seed_black_from ω,_,h,?_⟩
    exact (hexInsideWalk M.seed_in_edges cut path).mono (inter_subset_inter_right _ sub)
  · refine Or.inr ⟨_,h,_,M.seed_white_to ω,?_⟩
    have P := (hexOutsideWalk M.seed_in_edges cut path).mono (inter_subset_inter_right _ sub)
    apply (R398.Arm.walk_reverse P).reflectSkew_of_mapsTo M.seam
    intro z hz
    refine ⟨?_,M.reflect_sites hz.2⟩
    have col : ¬ M.paint ω z = true := hz.1
    change M.paint (reflectSkewConfig M.seam (R398.flipColors ω)) (M.reflect z) = true
    rw [M.paint_dual,M.reflect_reflect,Bool.eq_false_of_not_eq_true col]
    rfl

theorem trial_local : R398.Arm.SiteLocal M.sites {ω | M.trial ω} := by
  intro ω ν he
  have h : M.paintedOpen ω ∩ M.sites = M.paintedOpen ν ∩ M.sites := by
    ext z
    constructor <;> intro H
    · have h' : M.paint ω z = M.paint ν z := by unfold paint; rw [he z H.2]
      exact ⟨h'.symm.trans H.1,H.2⟩
    · have h' : M.paint ω z = M.paint ν z := by unfold paint; rw [he z H.2]
      exact ⟨h'.trans H.1,H.2⟩
  change (∃ x ∈ M.fromWire, ∃ y ∈ M.goalWire, Walk (M.paintedOpen ω ∩ M.sites) x y) ↔ _
  rw [h]
  rfl

theorem trial_lower : 1/2  ≤  (siteLaw R398.Arm.critical).real {ω | M.trial ω} := by
  let μ := siteLaw R398.Arm.critical
  let E : Set Config := {ω | M.trial ω}
  let F := M.dualBits ⁻¹' E
  have preserve : MeasurePreserving M.dualBits μ μ :=
    (measurePreserving_reflectSkewConfig M.seam R398.Arm.critical).comp
      ⟨R398.measurable_flipColors,R398.criticalLaw_map_flip⟩
  have mE : MeasurableSet E := M.trial_local.measurableSet (finite_skewSites _ _ _ _)
  have h : E ∪ F = univ := by
    ext ω
    simp only [mem_union,mem_univ,iff_true]
    exact M.trial_or_dual_trial ω
  have bound := measureReal_union_le (μ := μ) E F
  rw [h,show μ.real (univ : Set Config)=1 by simp [measureReal_def],
    preserve.measureReal_preimage mE.nullMeasurableSet] at bound
  linarith

#print axioms trial_lower

end
end KiwiLean.R404.Triangular.RectangleCrossing.MirrorFrame

