import KiwiLean.R398.KSArcParameters
import KiwiLean.R398.KSHexWireProjection

/-! # Physical labels on the exposed honeycomb halves
The label is the angular slot of the middle of the half-edge. No mark lies
in its relative interior. Continuity of the chart angle makes the label
constant there, and taking limits gives its exact closed-arc contacts. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology Classical
noncomputable section

structure MarkedBoundary {V : Set Site} (D : Pointed V) (z : Triple) where
  mid : Fin 4 → Mid
  exposed : ∀ i, exposedMid V (mid i)
  read : ∀ i, point (mid i)=D.edge (markAngle z i)

theorem exposed_active {V : Set Site} {m : Mid} (h : exposedMid V m) : Active V m := by
  obtain ⟨b,hb,_⟩ := h
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

theorem exposed_cut {V : Set Site} [Finite V] {e : Edge V} (h : exposedMid V e.val.1) :
    (exposedBits V).val e=1 := by
  apply (exposedBits_one_iff e).mpr
  obtain ⟨i,h,o⟩ := h
  cases i
  · exact Or.inl ⟨h,o⟩
  · exact Or.inr ⟨h,o⟩

def halfPoint {V : Set Site} (e : Edge V) (s : ℝ) : ℂ :=
  linearStep (actual (left e)) (actual (right e)) s

theorem halfPoint_cont {V : Set Site} (e : Edge V) : Continuous (halfPoint e) := by
  unfold halfPoint linearStep
  fun_prop

theorem halfPoint_inj {V : Set Site} (e : Edge V) : Function.Injective (halfPoint e) := by
  intro s t eq
  have ne : actual (right e)-actual (left e)≠0 := sub_ne_zero.mpr
    ((actual_injective V).ne (left_right_ne e e).symm)
  exact Complex.ofReal_injective (mul_right_cancel₀ ne (add_left_cancel eq))

theorem halfPoint_frontier {V : Set Site} [Finite V] {e : Edge V} (h : exposedMid V e.val.1) :
    MapsTo (halfPoint e) (Icc 0 1) (frontier (tileRegion V)) := by
  intro s hs
  apply stroke_frontier (exposed_cut h)
  rw [stroke_formula]
  exact ⟨s,hs,rfl⟩

namespace MarkedBoundary

variable {V : Set Site} {D : Pointed V} {z : Triple} (M : MarkedBoundary D z)

def markVertex (i : Fin 4) : Vertex V := middleVertex (exposed_active (M.exposed i))

theorem readVertex (i : Fin 4) : actual (M.markVertex i)=D.edge (markAngle z i) :=
  (actual_middle _).trans (M.read i)

include M

theorem half_unmarked_inner (e : Edge V) {s : ℝ} (hs : s∈Ioo 0 1) (i : Fin 4) :
    halfPoint e s≠D.edge (markAngle z i) := by
  intro eq
  have hx : actual (M.markVertex i) ∈ stroke (left e) (right e) := by
    rw [M.readVertex i,← eq,stroke_formula]
    exact ⟨s,⟨hs.1.le,hs.2.le⟩,rfl⟩
  rcases (actual_on_stroke (e := e) (Or.inl ⟨rfl,rfl⟩)).mp hx with le|ri
  · have c : halfPoint e s=halfPoint e 0 := by
      rw [eq,← M.readVertex,le,halfPoint,step_zero]
      rfl
    exact hs.1.ne (halfPoint_inj e c).symm
  · have c : halfPoint e s=halfPoint e 1 := by
      rw [eq,← M.readVertex,ri,halfPoint,step_one]
      rfl
    exact hs.2.ne (halfPoint_inj e c)

theorem half_unmarked_zero (e : Edge V) (i : Fin 4) :
    halfPoint e 0≠D.edge (markAngle z i) := by
  rw [halfPoint,step_zero,← M.readVertex]
  intro eq
  exact left_right_ne e (half (exposed_active (M.exposed i)) false)
    (actual_injective V eq)

theorem half_unmarked_one (e : Edge V) (i : Fin 4) (off : e.val.1≠M.mid i) :
    halfPoint e 1≠D.edge (markAngle z i) := by
  rw [halfPoint,step_one,← M.readVertex]
  intro eq
  have q := congrArg Subtype.val (actual_injective V eq)
  change Sum.inr e.val.1=Sum.inr (M.mid i) at q
  exact off (Sum.inr.inj q)

omit M

variable [Finite V]

theorem slot_eq_on_half {e : Edge V} (ee : exposedMid V e.val.1)
    {r s : ℝ} (hr : r∈Icc 0 1) (hs : s∈Icc 0 1)
    (no : ∀ t∈Icc (min r s) (max r s), ∀ j, halfPoint e t≠D.edge (markAngle z j)) :
    arcSlot z (D.offset (halfPoint e r)) = arcSlot z (D.offset (halfPoint e s)) := by
  let I := Icc (min r s) (max r s)
  have ss : I ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (le_min hr.1 hs.1) (max_le hr.2 hs.2)
  have sub : halfPoint e '' I ⊆ frontier (tileRegion V) := by
    rintro _ ⟨t,ht,rfl⟩
    exact halfPoint_frontier ee (ss ht)
  have cut : D.edge 0∉halfPoint e '' I := by
    rintro ⟨t,ht,eq⟩
    exact no t ht 0 eq
  have cont := (D.offset_cont sub cut).comp (halfPoint_cont e).continuousOn (mapsTo_image _ _)
  have off (t : ℝ) (ht : t∈I) (i : Fin 3) : D.offset (halfPoint e t)≠z i := by
    intro id
    have read := D.edge_offset (halfPoint_frontier ee (ss ht))
    rw [id] at read
    fin_cases i
    · exact no t ht 1 read.symm
    · exact no t ht 2 read.symm
    · exact no t ht 3 read.symm
  exact arcSlot_const cont off ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

def rawTag (D : Pointed V) (z : Triple) (e : Edge V) : Fin 4 :=
  arcSlot z (D.offset (halfPoint e (1/2)))

include M

theorem half_in_arc {e : Edge V} (cut : exposedMid V e.val.1) :
    MapsTo (halfPoint e) (Icc 0 1) (arcImage D z (rawTag D z e)) := by
  intro t ht
  have hf : Ioo (0:ℝ) 1 ⊆ halfPoint e ⁻¹' arcImage D z (rawTag D z e) := by
    intro s hs
    have inside : ∀ r∈Icc (min s (1/2)) (max s (1/2)), ∀ j,
        halfPoint e r≠D.edge (markAngle z j) := by
      intro r hr
      have rs : r∈Ioo 0 1 :=
        ⟨(lt_min hs.1 (by norm_num)).trans_le hr.1,hr.2.trans_lt (max_lt hs.2 (by norm_num))⟩
      exact M.half_unmarked_inner e rs
    have eq := slot_eq_on_half (D := D) (z := z) cut ⟨hs.1.le,hs.2.le⟩ (by norm_num : (1/2:ℝ)∈Icc 0 1) inside
    have side := halfPoint_frontier cut ⟨hs.1.le,hs.2.le⟩
    have no (i : Fin 3) : D.offset (halfPoint e s)≠z i := by
      intro h
      have eq := D.edge_offset side
      rw [h] at eq
      fin_cases i
      · exact M.half_unmarked_inner e hs 1 eq.symm
      · exact M.half_unmarked_inner e hs 2 eq.symm
      · exact M.half_unmarked_inner e hs 3 eq.symm
    have b : D.offset (halfPoint e s)∈Ioo 0 (2*π) :=
      ⟨D.offset_pos _,D.offset_lt side (M.half_unmarked_inner e hs 0)⟩
    have bd := arcSlot_mem b no
    rw [eq] at bd
    exact ⟨_,⟨bd.1.le,bd.2.le⟩,D.edge_offset side⟩
  have closed := (arcImage_closed D z (rawTag D z e)).preimage (halfPoint_cont e)
  exact closure_minimal hf closed ((closure_Ioo (by norm_num : (0:ℝ)≠1)).symm ▸ ht)

theorem tag_triangle {e f : Edge V} (he : exposedMid V e.val.1) (hf : exposedMid V f.val.1)
    (same : triAt e.val=triAt f.val) : rawTag D z e=rawTag D z f := by
  have A (a : Edge V) (cut : exposedMid V a.val.1) :
      rawTag D z a=arcSlot z (D.offset (halfPoint a 0)) := by
    apply slot_eq_on_half (D := D) (z := z) cut (hr:=by norm_num) (hs:=by norm_num)
    intro s hs
    have hb : s∈Icc (0:ℝ) (1/2) := by simpa using hs
    rcases hb.1.eq_or_lt with rfl|hs₀
    · exact M.half_unmarked_zero a
    · exact M.half_unmarked_inner a ⟨hs₀,hb.2.trans_lt (by norm_num)⟩
  rw [A e he,A f hf,halfPoint,halfPoint,step_zero,step_zero]
  have eq : left e=left f := Subtype.ext (congrArg Sum.inl same)
  rw [eq]

theorem tag_mid_unmarked {e f : Edge V} (he : exposedMid V e.val.1) (hf : exposedMid V f.val.1)
    (same : e.val.1=f.val.1) (no : ∀ i, e.val.1≠M.mid i) : rawTag D z e=rawTag D z f := by
  have A (a : Edge V) (cut : exposedMid V a.val.1) (no' : ∀ i, a.val.1≠M.mid i) :
      rawTag D z a=arcSlot z (D.offset (halfPoint a 1)) := by
    apply slot_eq_on_half (D := D) (z := z) cut (hr:=by norm_num) (hs:=by norm_num)
    intro s hs
    have hb : s∈Icc (1/2:ℝ) 1 := by
      rwa [min_eq_left (show (1/2:ℝ)≤1 by norm_num),max_eq_right (show (1/2:ℝ)≤1 by norm_num)] at hs
    rcases hb.2.eq_or_lt with rfl|hs₁
    · exact fun i => M.half_unmarked_one a i (no' i)
    · exact M.half_unmarked_inner a ⟨(by norm_num : (0:ℝ)<1/2).trans_le hb.1,hs₁⟩
  rw [A e he no,A f hf (fun i eq => no i (same.trans eq)),halfPoint,halfPoint,step_one,step_one]
  have eq : right e=right f := Subtype.ext (congrArg Sum.inr same)
  rw [eq]

theorem tag_mid_marked {e : Edge V} (he : exposedMid V e.val.1) (w : SC.Wide z)
    {i : Fin 4} (eq : e.val.1=M.mid i) : rawTag D z e=i ∨ rawTag D z e=i+3 := by
  apply marked_in_arc D w
  have h := M.half_in_arc he (show (1:ℝ)∈Icc 0 1 by norm_num)
  rw [halfPoint,step_one,actual_right,eq,M.read] at h
  exact h

theorem tags_same_hue {e f : Edge V} (he : exposedMid V e.val.1) (w : SC.Wide z)
    (same : e.val.1=f.val.1) (h : hue (rawTag D z e)=hue (rawTag D z f)) :
    rawTag D z e=rawTag D z f := by
  have hf : exposedMid V f.val.1 := same ▸ he
  by_cases marked : ∃ i, e.val.1=M.mid i
  · obtain ⟨i,eq⟩ := marked
    obtain (ea|ea) := M.tag_mid_marked he w eq <;>
      obtain (fa|fa) := M.tag_mid_marked hf w (same.symm.trans eq)
    all_goals rw [ea,fa] at h ⊢
    all_goals fin_cases i <;> simp [hue] at h
  · exact M.tag_mid_unmarked he hf same (fun i e => marked ⟨i,e⟩)

def bankTiles (D : Pointed V) (z : Triple) (i : Fin 4) : Set Site :=
  SC.tilesOn D (Icc (arcLo z i) (arcHi z i))

theorem face_contact_marked_arc {e : Edge V} (he : exposedMid V e.val.1) (b : Bool)
    (hb : face e.val.1 b∈V) : face e.val.1 b∈bankTiles D z (rawTag D z e) := by
  obtain ⟨c,hc,ho⟩ := he
  have same : b=c := by
    cases b <;> cases c <;> first | rfl | exact (ho hb).elim
  subst c
  have h := M.half_in_arc ⟨b,hb,ho⟩ (show (1:ℝ)∈Icc 0 1 by norm_num)
  rw [halfPoint,step_one,actual_right] at h
  obtain ⟨s,hs,eq⟩ := h
  refine ⟨face e.val.1 (!b),⟨hb,ho,?_⟩,s,hs,?_⟩
  · cases b
    · exact faces_adjacent _
    · exact adjacent_symm (faces_adjacent _)
  · cases b
    · exact eq
    · change D.edge s=middle (face₁ e.val.1) (face₀ e.val.1)
      rw [middle_swap]
      exact eq

def labels (w : SC.Wide z) : ArcLabels V where
  tag := rawTag D z
  contact := bankTiles D z
  touches := fun _ h b inside => M.face_contact_marked_arc h b inside
  tri_same := fun _ _ same he hf => M.tag_triangle he hf same
  mid_same_hue := fun _ _ same ex hueEq => M.tags_same_hue ex w same hueEq

#print axioms half_unmarked_inner
#print axioms half_in_arc
#print axioms labels

end MarkedBoundary
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
