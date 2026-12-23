import KiwiLean.R404.Dec23FixedDiskGuard
/-! The finite signed disk deck requires only deterministic spatial facts,
with every inspected edge named before sampling. The full finite-cluster
volume and any unverified nearcritical law play no part in this record. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

structure SparseSiteDeck (ι:Type*) [Fintype ι] (W I:Finset Site)(o:Site)(r:ℝ)(s M N:ℕ) where
  idx : Site→ι
  Q : ι→Set Site
  far : ι→Finset ι
  J : Finset ι
  active : Finset ι
  D : Finset (ι×ι)
  cover : ∀z∈I,idx z∈active
  seen : ∀i∈active,∀j∈far i∪J,(i,j)∈D
  self : ∀y∈W,y∈Q (idx y)
  small : ∀y∈W,Q (idx y)⊆boxAround y (s-1)
  farB : ∀z∈I,∀a∈Q (idx z),∀b∈finiteTerminalUnion J Q,2*r≤dist (equilateral a) (equilateral b)
  rim : occupiedRim (boxAround o N)⊆finiteTerminalUnion J Q
  sep : ∀z∈I,∀j∈far (idx z),∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b)
  collar : ∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M

/-- All locations and all requested edges are chosen using an upper
radius, *before* selecting a common right-good radius in a range. -/
def activeCenters {ι:Type*} [Fintype ι] (c:ι→PhysicalPlane)(u:ℝ):Finset ι:=
  Finset.univ.filter (fun i=>‖c i‖≤u)
def farCenters {ι:Type*} [Fintype ι] (c:ι→PhysicalPlane)(γ H:ℝ)(i:ι):Finset ι:=
  Finset.univ.filter (fun j=>2*γ+2*H≤dist (c i) (c j))
def sparseEdges {ι:Type*} [Fintype ι] (A J:Finset ι)(f:ι→Finset ι):Finset (ι×ι):=
  Finset.univ.filter (fun z=>z.1∈A ∧ z.2∈f z.1∪J)

theorem remote_radius_cost {R u e b:ℝ}(rp:0<R){n:ℕ}(room:6*(n:ℝ)≤(b-u-e)*R)
    {ι:Type*}(cs:ι→PhysicalPlane)(J:Finset ι){z:Site}(central:‖scaledEquilateral R z‖≤u)
    (y:Site)(hy:y∈finiteTerminalUnion (remoteDiskLabels 0 b cs J) (fun j=>locatedDisk R (cs j) e)):
    3*n≤latticeDist z y:=by
  obtain ⟨j,h,own⟩:=hy
  have large:b≤dist (cs j) 0:=(Finset.mem_filter.mp h).2
  have tri:=dist_triangle (cs j) (scaledEquilateral R y) 0
  rw [dist_comm (cs j) (scaledEquilateral R y)] at tri
  have route:=dist_triangle (scaledEquilateral R y) (scaledEquilateral R z) 0
  rw [dist_comm (scaledEquilateral R y) (scaledEquilateral R z),dist_zero_right (scaledEquilateral R z)] at route
  have far:b-u-e≤dist (scaledEquilateral R z) (scaledEquilateral R y):=by
    linarith only [tri,route,central,large,(show dist (scaledEquilateral R y) (cs j)≤e from own)]
  rw [dist_scaledEquilateral_eq rp] at far
  have physical:=point_to_axial_radius (z:=z) (y:=y)
  rw [dist_eq_norm,←equilateral_sub_eq] at physical
  have h':6*(n:ℝ)≤2*(latticeDist z y:ℝ):=(room.trans ((le_div_iff₀ rp).mp far)).trans physical
  exact_mod_cast (show 3*(n:ℝ)≤(latticeDist z y:ℝ) by linarith only [h'])

theorem sparse_uses_only_regular_pairs {ι:Type*}[Fintype ι](cs:ι→PhysicalPlane){γ H u b:ℝ}
    (gp:0<γ)(room:u+2*H<b):
    ∀z∈sparseEdges (activeCenters cs u) (remoteDiskLabels 0 b cs Finset.univ) (farCenters cs γ H),
      2*H<dist (cs z.1) (cs z.2):=by
  intro z hz
  obtain ⟨az,seen⟩:=(Finset.mem_filter.mp hz).2
  rcases Finset.mem_union.mp seen with x|x
  · have far:2*γ+2*H≤dist (cs z.1) (cs z.2):=(Finset.mem_filter.mp x).2
    linarith only [gp,far]
  · have u':‖cs z.1‖≤u:=(Finset.mem_filter.mp az).2
    have far:b≤dist (cs z.2) 0:=(Finset.mem_filter.mp x).2
    have tri:=dist_triangle (cs z.2) (cs z.1) 0
    rw [dist_comm (cs z.2) (cs z.1),dist_zero_right (cs z.1)] at tri
    linarith only [u',far,tri,room]

#print axioms remote_radius_cost
#print axioms sparse_uses_only_regular_pairs
end KiwiLean.R404.Triangular.RecordCross
end
