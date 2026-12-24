import KiwiLean.R404.PivotalLanding
import KiwiLean.R404.PivotalScan
import KiwiLean.R398.KSHexOpposite
import KiwiLean.R404.TriangularReservoirResampling

/-! # A bounded pattern forcing a center pivotal

Force the two source and target tracks open and every other site in
a slightly larger disk closed. After closing zero the two components
are isolated. Any remaining connection would stay outside the disk,
contradicting the existence of an auxiliary crossing of the other
two sides inside the disk. The auxiliary crossing needs no colors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

def pool (R : ℝ) := {i : Site | ‖center i‖ ≤ R}

theorem pool_zero {R : ℝ} (rp : 0 < R) : 0 ∈ pool R := by
  have eq : center 0 = 0 := by
    simpa only [zero_smul,Nat.cast_zero] using center_nsmul (0:Site) 0
  change ‖center 0‖ ≤ R
  rw [eq,norm_zero];exact rp.le

theorem pool_step {R : ℝ} {x y : Site} (hx : x ∈ pool R) (adj : adjacent x y) :
    y ∈ pool (R+1) := by
  have t := dist_triangle (center y) (center x) 0
  rw [dist_zero_right,dist_zero_right,unit_distance (adjacent_symm adj)] at t
  change ‖center x‖ ≤ R at hx
  change ‖center y‖ ≤ _
  linarith

variable {V T U : Set Site} {D : Pointed V} {h M a b R : ℝ}

theorem Landing.connect (l : Landing D a b h M T) {A : Set Site} (zero : 0 ∈ A)
    (sub : T ⊆ A) :
    ∃ i j : Site, Exposed V i j ∧ D.offset (middle i j) ∈ Ioo a b ∧ Walk A 0 i := by
  obtain ⟨v,i,j,adj,e,path⟩ := l.path
  exact ⟨i,j,e,l.contacts _ path.target_mem _ e,
    ((Walk.refl zero).tail adj (sub path.1)).trans (path.mono sub)⟩

theorem Landing.tiles (l : Landing D a b h M T) {A : Set Site} (zero : 0 ∈ A)
    (sub : T ⊆ A) : ∃ i ∈ SC.tilesOn D (Icc a b), Walk A 0 i := by
  obtain ⟨i,j,e,range,path⟩ := l.connect zero sub
  exact ⟨i,⟨j,e,_,Ioo_subset_Icc_self range,D.edge_offset e.mem⟩,path⟩

theorem away_tracks (off : isolated T U) (t : T ⊆ pool R) (u : U ⊆ pool R)
    {A : Set Site} (sub : A ∩ pool (R+1) ⊆ T ∪ U)
    {x y : Site} (walk : Walk A x y) (left : x ∉ U) (right : y ∉ T) :
    Walk (A \ pool R) x y := by
  have noT : x ∉ T := by
    intro start
    rcases walk.stay_or_first_exit start with inside|⟨i,j,path,e,hj,bad⟩
    · exact right inside.target_mem.2
    have mem := path.target_mem.2
    exact (off _ mem _ ((sub ⟨hj,pool_step (t mem) e⟩).resolve_left bad)).2 e
  have start : x ∈ (pool R)ᶜ := by
    intro hx
    have big : x ∈ pool (R+1) := (show ‖center x‖ ≤ R from hx).trans (by linarith)
    exact (sub ⟨walk.1,big⟩).elim noT left
  rcases walk.stay_or_first_exit start with inside|⟨i,j,path,e,hj,bad⟩
  · exact inside
  have core : j ∈ pool R := not_not.mp bad
  have big : j ∈ pool (R+1) := (show ‖center j‖ ≤ R from core).trans (by linarith)
  have im := sub ⟨path.target_mem.1,pool_step core (adjacent_symm e)⟩
  exact False.elim (path.target_mem.2 (im.elim (@t i) (@u i)))

def pin (R : ℝ) (T U : Set Site) : Set Config :=
  {ω | ∀ i ∈ pool (R+1), ω i = true ↔ i = 0 ∨ i ∈ T ∪ U}

private theorem pin_flip {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem pin_pivot (dom : Domain V) {z : Triple} (tag : Tagged D z)
    (A : Landing D 0 (z 0) h M T) (C : Landing D (z 1) (z 2) h M U)
    (off : isolated T U) {T' U' : Set Site}
    (B : Landing D (z 0) (z 1) h M T') (E : Landing D (z 2) (2*π) h M U')
    (rp : 0 < 2*accessBound M h+1) :
    pin (2*accessBound M h+1) T U ⊆ pivotal (D.quad dom z).event 0 := by
  let R := 2*accessBound M h+1
  intro ω hω same
  have small : pool R ⊆ pool (R+1) := fun i hi =>
    (show ‖center i‖ ≤ R from hi).trans (by linarith)
  have occ : ω 0 = true := (hω _ (small (pool_zero rp))).mpr (Or.inl rfl)
  have white : 0 ∈ openSites ω ∩ V := ⟨occ,dom.2.1⟩
  obtain ⟨i,j,e,first,p⟩ := A.connect white fun x hx =>
    ⟨(hω _ (small (A.bound _ hx))).mpr (Or.inr (Or.inl hx)),A.inside hx⟩
  obtain ⟨k,l,f,last,q⟩ := C.connect white fun x hx =>
    ⟨(hω _ (small (C.bound _ hx))).mpr (Or.inr (Or.inr hx)),C.inside hx⟩
  have yes : ω ∈ (D.quad dom z).event := ⟨i,⟨j,e,first.2⟩,k,⟨l,f,last⟩,p.symm.trans q⟩
  obtain ⟨x,⟨a,ea,ha⟩,y,⟨c,ec,hc⟩,walk⟩ := same.mp yes
  have sub : (openSites (flipAt 0 ω) ∩ V) ∩ pool (R+1) ⊆ T ∪ U := by
    rintro w ⟨⟨hw,_⟩,big⟩
    change flipAt 0 ω w = true at hw
    by_cases eq : w = 0
    · simp [eq,flipAt,occ] at hw
    rw [pin_flip eq] at hw
    exact ((hω w big).mp hw).resolve_left eq
  have avoid := away_tracks (R := R) off A.bound C.bound sub walk
    (fun hx => (tag.first.trans (C.contacts x hx a ea).1).not_ge ha.le)
    (fun hy => (tag.first.trans hc.1).not_ge (A.contacts y hy c ec).2.le)
  have zero : 0 ∈ V ∩ pool R := ⟨dom.2.1,pool_zero rp⟩
  obtain ⟨m,hm,r⟩ := B.tiles zero fun i hi => ⟨B.inside hi,B.bound i hi⟩
  obtain ⟨n,hn,s⟩ := E.tiles zero fun i hi => ⟨E.inside hi,E.bound i hi⟩
  exact KS.Hex.opposite_closed_arc_crossings_disjoint (D := D) (z := z)
    (fun _ hw => hw.1.2) (fun _ hw => hw.1)
    (Set.disjoint_left.mpr fun _ w v => w.2 v.2)
    ⟨a,ea,_,⟨(D.offset_pos _).le,ha.le⟩,D.edge_offset ea.mem⟩
    ⟨c,ec,_,Ioo_subset_Icc_self hc,D.edge_offset ec.mem⟩ hm hn avoid (r.symm.trans s)

#print axioms pin_pivot
end KiwiLean.R404.Triangular.PivotalAngle
