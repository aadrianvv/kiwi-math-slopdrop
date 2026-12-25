import KiwiLean.R404.RingRoughRouteLabels

/-! A finite angular test. Four sectors in cyclic order must reach
the inner face of the disk in alternating colours. Two sectors of
the same colour are forbidden to reach a common second-row gate.
This second clause uses only ordinary two-terminal path indicators. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates RimRead
open scoped Classical

variable {l r h s : ℕ} {R : ℝ} {u : Config}

def secondGate (r : ℕ) (j : Fin (8*(2*l))) := gate r (rowPoint (2*l) r j)

def road (R : ℝ) (r : ℕ) (u : Config) (b : Bool) (i : Fin (8*l)) (T : Set Site) :=
  across (diskColor R (l*r-1) u b) (sector r i) T

def observe (l r : ℕ) (R : ℝ) (u : Config) : Prop :=
  ∃ (b : Bool) (L : Fin 4 → Fin (8*l)), StrictMono L ∧
    (∀ i, road R r u (parityColor b i) (L i) (diskExit (R-1))) ∧
    ∀ i j, i ≠ j → parityColor b i = parityColor b j → ∀ a : Fin (8*(2*l)),
      ¬(road R r u (parityColor b i) (L i) (secondGate r a) ∧
        road R r u (parityColor b j) (L j) (secondGate r a))

theorem middle_gate (scale : RoadScale l r h s R) {x y : Site} {W : Set Site}
    (start : latticeDist 0 x = l*r) (stop : y ∈ diskExit (R-1)) (path : Walk W x y) :
    ∃ a : Fin (8*(2*l)), ∃ z ∈ secondGate r a, Walk W x z := by
  have far := scale.far stop
  have size := scale.gap
  obtain ⟨z,key,p⟩ := walk_first_hit_radius_prefix (c:=0) (r:=2*l*r) path
    (show latticeDist 0 x ≤ 2*l*r by rw [mul_assoc];omega)
    (not_le.mpr (show 2*l*r < latticeDist 0 y by rw [mul_assoc];omega))
  obtain ⟨c,hc,hit⟩ := row_cover scale.pos (show 2 ≤ 2*l*r by rw [mul_assoc];omega) key
  obtain ⟨a,rfl⟩ := row_mem.mp hc
  exact ⟨a,z,hit,p.mono inter_subset_left⟩

theorem observe_ordered (scale : RoadScale l r h s R) (hit : observe l r R u) :
    Nonempty (InnerOrdered (l*r-1) (diskExit (R-1)) u) := by
  obtain ⟨b,L,order,arms,apart⟩ := hit
  choose x near y far path using arms
  let W := fun i => diskColor R (l*r-1) u (parityColor b i)
  let V := fun i => {z | Walk (W i) (x i) z}
  have bridge (i) : Walk (V i) (x i) (y i) :=
    ((path i).restrict_of_component (V:=V i) (fun _ q => q)).mono inter_subset_right
  have eq : l*r-1+1 = l*r := Nat.sub_add_cancel (by have := scale.gap;omega)
  refine ⟨⟨b,x,fun i => (near i).1.trans eq.symm,?_,V,?_,?_,fun i => ⟨_,far i,bridge i⟩⟩⟩
  · rw [eq]
    exact fun i j ij => sector_order (near i) (near j) (order ij)
  · intro i j ne
    apply disjoint_left.mpr
    intro z hi hj
    change Walk (W i) (x i) z at hi
    change Walk (W j) (x j) z at hj
    have same := hi.target_mem.2.2.symm.trans hj.target_mem.2.2
    have we : W j = W i := by unfold W; rw [same]
    obtain ⟨a,w,cell,track⟩ := middle_gate scale (near i).1 (far i) (path i)
    have link : Walk (W j) (x j) w := hj.trans (by rw [we]; exact hi.symm.trans track)
    exact apart i j ne same a ⟨⟨_,near i,_,cell,track⟩,⟨_,near j,_,cell,link⟩⟩
  intro i z hz
  exact (Walk.target_mem (show Walk (W i) (x i) z from hz)).2

#print axioms observe_ordered
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
