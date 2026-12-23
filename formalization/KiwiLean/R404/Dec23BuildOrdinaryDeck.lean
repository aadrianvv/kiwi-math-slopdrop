import KiwiLean.R404.Dec23SparsePhysicalDeck
import KiwiLean.R404.Dec23FixedCartesianDeck
/-! Construction of the actual finite read, with a deck independent of
mesh and a radius independent of every random state. A finite list of
ordinary equal-radius, separated disk-pair tests is enough. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

theorem actual_origin_scaled_zero (R:ℝ):scaledEquilateral R 0=0:=by
  simp [scaledEquilateral,equilateral]

theorem build_ordinary_site_deck {ι:Type*} [Fintype ι] (W I:Finset Site)(inc:I⊆W)
    (idx:Site→ι)(cs:ι→PhysicalPlane){R e H γ u b:ℝ}{s M N:ℕ}
    (rp:0<R)(eH:e≤H)(fits:4*e*R≤((s-1:ℕ):ℝ))(wide:2*R*(b+e)≤N)
    (room:u+3*e+2*γ≤b)(short:(4*γ+8*H)*R≤(M:ℝ))
    (all:∀y∈W,y∈locatedDisk R (cs (idx y)) e)
    (central:∀z∈I,‖scaledEquilateral R z‖≤u)
    (frame:occupiedRim (boxAround 0 N)⊆(W:Set Site)):
    ∃A:SparseSiteDeck ι W I 0 (γ*R) s M N,
    A.idx=idx ∧ A.Q=(fun j=>locatedDisk R (cs j) e) ∧ A.active=activeCenters cs (u+H) ∧
    A.far=farCenters cs γ H ∧ A.J=remoteDiskLabels 0 b cs Finset.univ ∧
    A.D=sparseEdges (activeCenters cs (u+H)) (remoteDiskLabels 0 b cs Finset.univ) (farCenters cs γ H):=by
  let Q:=fun j=>locatedDisk R (cs j) e
  let J:=remoteDiskLabels 0 b cs Finset.univ
  let active:=activeCenters cs (u+H)
  let far:=farCenters cs γ H
  let D:=sparseEdges active J far
  have obs (x:Site)(wx:x∈W):x∈Q (idx x):=all x wx
  have rootSeen (x:Site)(hx:x∈I):idx x∈active:=by
    have H₁:=dist_triangle (cs (idx x)) (scaledEquilateral R x) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (cs (idx x)) (scaledEquilateral R x)] at H₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [H₁,central x hx,(show dist (scaledEquilateral R x) (cs (idx x))≤e from obs x (inc hx)),eH]⟩
  have B:occupiedRim (boxAround 0 N)⊆finiteTerminalUnion J Q:=by
    have X:=finite_remote_disks_cover_rim rp 0 N wide idx cs Finset.univ (fun y hy=>⟨Finset.mem_univ _,obs y (frame hy)⟩)
    simpa only [actual_origin_scaled_zero] using X
  have fb (z:Site)(zi:z∈I):∀x∈Q (idx z),∀y∈finiteTerminalUnion J Q,2*(γ*R)≤dist (equilateral x) (equilateral y):=
    remote_cells_are_separated 0 rp room cs Finset.univ (by rw [dist_zero_right];exact central z zi) (obs z (inc zi))
  have lift {x:Site}{j:ι}(v:x∈Q j):x∈locatedDisk R (cs j) H:=(show dist (scaledEquilateral R x) (cs j)≤e from v).trans eH
  let G:SparseSiteDeck ι W I 0 (γ*R) s M N:={
    idx:=idx,Q:=Q,far:=far,J:=J,active:=active,D:=D,cover:=rootSeen,
    seen:=fun i ai j hj=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai,hj⟩,
    self:=obs,small:=fun y wy=>disk_cell_small rp fits (obs y wy),farB:=fb,rim:=B,
    sep:=fun _ _ _ hj _ xa _ yb=>(disk_pair_far_or_short rp (lift xa) (lift yb)).1 (Finset.mem_filter.mp hj).2,
    collar:=by
      intro z zi y wy h
      have fail:¬2*γ+2*H≤dist (cs (idx z)) (cs (idx y)):=fun yes=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
      exact_mod_cast (((disk_pair_far_or_short rp (lift (obs z (inc zi))) (lift (obs y wy))).2 fail).trans short)}
  exact ⟨G,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms build_ordinary_site_deck
end KiwiLean.R404.Triangular.RecordCross
end
