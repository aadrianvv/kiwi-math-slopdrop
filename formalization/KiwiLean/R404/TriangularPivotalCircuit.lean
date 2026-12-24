import KiwiLean.R404.TriangularPivotalRay
import KiwiLean.R404.TriangularStarNeighborhoodCircuit

/-! # The exterior cycle at a circular one-arm pivotal site

The failed cluster is finite and connected. Its genuine closed
neighbor cycle surrounds the origin, the successful walk exits
this cycle, and its sole possible common site with the cycle is
the flipped vertex. -/

namespace KiwiLean.R404.Triangular

open Set Function SimpleGraph
open scoped Classical
noncomputable section

def armPivotal (r : ℝ) (x : Site) (ω : Config) : Prop :=
  EuclideanArm r (Function.update ω x true) ∧ ¬EuclideanArm r (Function.update ω x false)

namespace Pivotal

theorem walk_interval {x y : Site} (p : latticeWalkGraph.Walk x y)
    {i j : ℕ} (hij : i≤j) (hj : j≤p.length) :
    Walk (p.getVert '' Icc i j) (p.getVert i) (p.getVert j) := by
  have H (k : ℕ) (hk : k≤j-i) : Walk (p.getVert '' Icc i j) (p.getVert i) (p.getVert (i+k)) := by
    induction k with
    | zero =>
      rw [add_zero]
      exact Walk.refl ⟨i,⟨le_rfl,hij⟩,rfl⟩
    | succ k ih =>
      have hw := ih (by omega)
      have ht : p.getVert (i+(k+1)) ∈ p.getVert '' Icc i j := ⟨_,⟨by omega,by omega⟩,rfl⟩
      exact hw.tail (by simpa only [add_assoc] using p.adj_getVert_succ (show i+k<p.length by omega)) ht
  simpa only [Nat.add_sub_of_le hij] using H (j-i) le_rfl

theorem exists_simple_walk {U : Set Site} {x y : Site} (h : Walk U x y) :
    ∃ p : latticeWalkGraph.Walk x y, p.IsPath ∧ ∀ z∈p.support, z∈U := by
  obtain ⟨hx,hp⟩ := h
  have path : ∃ p : latticeWalkGraph.Walk x y, ∀ z∈p.support, z∈U := by
    induction hp with
    | refl => exact ⟨.nil,by simpa using hx⟩
    | @tail a b _ he ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨p.concat he.1,fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hv
      exact hv.elim (hp v) (fun h => h.symm ▸ he.2)
  obtain ⟨p,hp⟩ := path
  exact ⟨p.bypass,p.bypass_isPath,fun z hz => hp z (p.support_bypass_subset_support hz)⟩

structure CircuitWitness (r : ℝ) (x : Site) (ω : Config) where
  cycle : LatticeCycle
  target : Site
  path : latticeWalkGraph.Walk 0 target
  surround : cycle.Surrounds 0
  pivot_on_cycle : x∈cycle.vertices
  pivot_on_path : x∈path.support
  path_simple : path.IsPath
  target_radius : r≤euclideanRadius target
  target_outside : target∉cycle.inside 0
  cycle_closed : ∀ q ∈ cycle.vertices, (Function.update ω x false) q=false
  cycle_local : ∀ q ∈ cycle.vertices, euclideanRadius q<r+1
  path_open_local : ∀ q ∈ path.support,
    (Function.update ω x true) q=true ∧ euclideanRadius q<r+1

theorem exists_circuitWitness {r : ℝ} {x : Site} {ω : Config} (hr : 0<r) (hx : x≠0)
    (piv : armPivotal r x ω) : Nonempty (CircuitWitness r x ω) := by
  let L := Function.update ω x false
  let H := Function.update ω x true
  let A := originCluster L
  obtain ⟨y,hy,hyTop,hPath⟩ := (euclideanArm_iff_bounded_first_exit hr).mp piv.1
  obtain ⟨p,hSimple,hSupp⟩ := exists_simple_walk hPath
  have zeroOpen : H 0=true := (hSupp _ p.start_mem_support).1
  have ca : 0∈A := by
    apply (origin_mem_iff L).mpr
    simpa only [L,H,Function.update_of_ne hx.symm] using zeroOpen
  have hRad (s : Site) (hs : s∈A) : euclideanRadius s<r := by
    by_contra! h
    exact piv.2 ⟨s,hs,h⟩
  have fin : A.Finite := (finite_euclideanDisk r).subset (fun _ hz => hRad _ hz)
  let S := fin.toFinset
  have eq : (S : Set Site)=A := fin.coe_toFinset
  have conn : ∀ z∈S, Walk (S : Set Site) 0 z := by
    intro z hz
    rw [eq]
    have hz' : z∈A := eq ▸ (show z∈(S : Set Site) from hz)
    exact ((mem_originCluster_iff_walk.mp hz').restrict_of_component
      (fun _ hw => mem_originCluster_iff_walk.mpr hw)).mono inter_subset_right
  have bound : (S : Set Site) ⊆ boxAround 0 ⌈2*r⌉₊ := by
    rw [eq]
    intro z hz
    have le : (siteRadius z:ℝ) ≤ (⌈2*r⌉₊:ℝ) :=
      (latticeRadius_le_twice_euclidean z).trans (le_trans (by linarith [hRad z hz]) (Nat.le_ceil _))
    simpa [boxAround,latticeDist] using (show siteRadius z ≤ ⌈2*r⌉₊ by exact_mod_cast le)
  obtain ⟨C,extC,sur,_,_⟩ := exists_simple_exterior_neighborhood_cycle S
    (show 0 ∈ (S : Set Site) from eq.symm ▸ ca) bound conn
  rw [eq] at extC
  have closed (q : Site) (hq : q∈C.vertices) : L q=false := by
    obtain ⟨outside,a,ha,e⟩ := extC hq
    by_contra h
    have openq : L q=true := Bool.eq_true_of_not_eq_false h
    exact outside (mem_originCluster_iff_walk.mpr ((mem_originCluster_iff_walk.mp ha).tail e openq))
  have localC (q : Site) (hq : q∈C.vertices) : euclideanRadius q<r+1 := by
    obtain ⟨_,a,ha,e⟩ := extC hq
    exact (adjacent_euclideanRadius_le e).trans_lt (by linarith only [hRad a ha])
  have out := C.circular_exit_outside sur hr hy hRad (fun _ q => (extC q).2)
  have hits : ∃ z ∈ p.support, z∈C.vertices := by
    by_contra! miss
    have W : Walk C.verticesᶜ 0 y := by
      have W' := (walk_interval p (Nat.zero_le p.length) le_rfl).mono
        (show p.getVert '' Icc 0 p.length ⊆ C.verticesᶜ from
          fun _ ⟨k,_,eq⟩ => eq ▸ miss _ (p.getVert_mem_support k))
      simpa only [p.getVert_zero,p.getVert_length] using W'
    exact out (C.inside_of_walk_disjoint_vertices (C.center_mem_inside sur.1) W (Set.disjoint_left.mpr fun _ e q => e q))
  obtain ⟨z,hzp,hzC⟩ := hits
  have zx : z=x := by
    by_contra ne
    have op := (hSupp z hzp).1
    have cl := closed z hzC
    change H z=true at op
    simp only [H,Function.update_of_ne ne] at op
    simp only [L,Function.update_of_ne ne] at cl
    exact Bool.false_ne_true (cl.symm.trans op)
  subst z
  exact ⟨⟨C,y,p,sur,hzC,hzp,hSimple,hy,out,closed,localC,hSupp⟩⟩

end Pivotal

#print axioms Pivotal.exists_circuitWitness

end
end KiwiLean.R404.Triangular

