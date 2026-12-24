import KiwiLean.R404.Dec23GPSGridFootprints
import KiwiLean.R404.Dec23GPSOverlapGraph

/-! A fixed finite family of parent and overlap windows, independent of the
mesh, covers the actual lattice walk in any perforated board. Along each
edge of the graph a full overlap cluster at radius h is shared. -/
noncomputable section
open Real Set Relation Metric
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Grid

def patch (η:ℝ) (j:Site):Set (ℝ×ℝ) := Metric.ball (center η j) (3*η)

theorem ball_cover {R η:ℝ} (rp:0<R) (ep:0<η) {h:ℕ} (size:(h+1:ℝ)<η*R) (x:Site):
    boxAround x (h+1)⊆axialMesh R ⁻¹' patch η (address η (axialMesh R x)):=by
  intro z hz
  have H:dist (axialMesh R x) (axialMesh R z)<η:=by
    rw [show dist (axialMesh R x) (axialMesh R z)=(latticeDist x z:ℝ)/R from dist_scaledCoordinates rp _ _]
    apply (div_lt_iff₀ rp).mpr
    exact (show (latticeDist x z:ℝ)≤h+1 by exact_mod_cast (show latticeDist x z≤h+1 from hz)).trans_lt size
  have G:=rounding ep (axialMesh R x)
  apply Metric.mem_ball.mpr
  apply (dist_triangle _ (axialMesh R x) _).trans_lt
  rw [dist_comm (axialMesh R z) (axialMesh R x)]
  linarith only [H,G,ep]

/-- Every graph vertex is indexed by a fixed finite set: lattice seeds in U
are just representatives for the actual unlabelled parent components. -/
theorem fixed_patch_graph {R η B:ℝ} (rp:0<R) (ep:0<η) (U:Set Site)
    (bound:∀x∈U,axialMesh R x∈Metric.closedBall (0:ℝ×ℝ) B) {h:ℕ}
    (pos:0<h) (size:(h+1:ℝ)<η*R) {x y:Site} (gap:2*h≤latticeDist x y):
    let J:=(finite_addresses (B:=B) ep).toFinset
    ∃pick:Site→Site,(∀z∈U,pick z∈J) ∧ (Walk U x y ↔ x∈U ∧
      ReflTransGen (Overlap.joins U (fun j=>axialMesh R ⁻¹' patch η j) h) (pick x,x) (pick y,y)):=by
  intro J
  let pick:=fun z=>address η (axialMesh R z)
  refine ⟨pick,fun z hz=>?_,Overlap.patch_graph U _ pick h pos (fun i _ j hj=>ball_cover rp ep size i hj.2) gap⟩
  apply (finite_addresses (B:=B) ep).mem_toFinset.mpr
  exact ⟨axialMesh R z,bound z hz,rfl⟩

/-- A small patch and every subpatch can meet at most one of the rounded
holes; no restriction on the number of perforations is necessary. -/
theorem at_most_one {X I:Type*} [PseudoMetricSpace X] {W:Set X} {ρ w:ℝ} (c:I→X)
    (narrow:∀x∈W,∀y∈W,dist x y≤w)
    (sep:∀i j,i≠j→2*ρ+w<dist (c i) (c j)):
    ∀i j,(W∩Metric.closedBall (c i) ρ).Nonempty→(W∩Metric.closedBall (c j) ρ).Nonempty→i=j:=by
  rintro i j ⟨x,hx,hxi⟩ ⟨y,hy,hyj⟩;by_contra ne
  have a:=Metric.mem_closedBall.mp hxi;have b:=Metric.mem_closedBall.mp hyj
  have d:dist (c i) (c j)≤dist (c i) x+dist x y+dist y (c j):=
    (dist_triangle _ y _).trans (add_le_add (dist_triangle _ x _) (le_refl _))
  rw [dist_comm (c i) x] at d
  linarith only [narrow x hx y hy,a,b,d,sep i j ne]

theorem remove_local {X I:Type*} {W:Set X} (H:I→Set X)
    (one:∀i j,(W∩H i).Nonempty→(W∩H j).Nonempty→i=j):
    (W \ (⋃i,H i)=W) ∨ ∃i,W \ (⋃j,H j)=W \ H i:=by
  by_cases hit:∃i,(W∩H i).Nonempty
  · obtain ⟨i,hi⟩:=hit;right;refine ⟨i,?_⟩
    ext x;constructor
    · exact fun h=>⟨h.1,fun mem=>h.2 (Set.mem_iUnion.mpr ⟨i,mem⟩)⟩
    · rintro ⟨hx,no⟩;refine ⟨hx,?_⟩;intro all
      obtain ⟨j,mem⟩:=Set.mem_iUnion.mp all
      have eq:=one i j hi ⟨x,hx,mem⟩
      exact no (eq.symm ▸ mem)
  · left;apply Set.Subset.antisymm Set.sdiff_subset
    intro x hx;refine ⟨hx,?_⟩;intro all
    obtain ⟨i,mem⟩:=Set.mem_iUnion.mp all;exact hit ⟨i,x,hx,mem⟩

#print axioms fixed_patch_graph
#print axioms at_most_one
#print axioms remove_local
end KiwiLean.R404.Triangular.GPSNetwork.Grid
