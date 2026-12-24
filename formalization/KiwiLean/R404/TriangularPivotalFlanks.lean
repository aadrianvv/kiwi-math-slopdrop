import KiwiLean.R404.TriangularPivotalCircuit
import KiwiLean.R404.TriangularShortcutClosedArms

/-! # The two open flanks and the two closed flanks at a pivotal site

The open branches are taken from distinct index intervals of one
simple successful path after removing the pivotal site. The closed
branches come from opposite arcs of the actual failed-cluster
cycle. Every branch is clipped at the literal max-norm test box;
only the main one-arm cutoff is Euclidean. -/

namespace KiwiLean.R404.Triangular

open Set Function SimpleGraph
open scoped Classical
noncomputable section

namespace LatticeCycle

theorem exists_vertex_outside_pivotal_box {C : LatticeCycle} {c x : Site} {t : ℕ}
    (sur : C.Surrounds c) (far : c∉boxAround x t) :
    (C.vertices ∩ (boxAround x t)ᶜ).Nonempty := by
  by_contra h
  have bound : C.vertices ⊆ boxAround x t := by
    intro z hz
    by_contra e
    exact h ⟨z,hz,e⟩
  obtain ⟨R,hR⟩ := sur.2
  obtain ⟨y,hy,path⟩ := exists_walk_outside_box far (latticeDist x c+R)
  have inside := C.inside_of_walk_disjoint_vertices (C.center_mem_inside sur.1) path
    (Set.disjoint_left.mpr fun _ e q => e (bound q))
  exact hy ((latticeDist_triangle x c y).trans (Nat.add_le_add_left (hR inside) _))

end LatticeCycle

namespace Pivotal

structure OpenFlank (ω : Config) (x : Site) (t : ℕ) where
  region : Set Site
  source : Site
  target : Site
  good : region ⊆ openSites ω ∩ boxAround x t
  near : source ∈ boxAround x 1
  far : latticeDist x target=t
  walk : Walk region source target

namespace CircuitWitness

variable {r : ℝ} {x : Site} {ω : Config} (W : CircuitWitness r x ω)

theorem index (hx : x≠0) : ∃ k : ℕ, 0<k ∧ k≤W.path.length ∧ W.path.getVert k=x := by
  obtain ⟨k,eq,hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp W.pivot_on_path
  have kp : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e,W.path.getVert_zero] at eq
    exact hx eq.symm
  exact ⟨k,kp,hk,eq⟩

theorem open_segment {i j k : ℕ} (hj : j≤W.path.length) (hk : k≤W.path.length)
    (kx : W.path.getVert k=x) (off : k∉Icc i j) :
    W.path.getVert '' Icc i j ⊆ openSites (Function.update ω x false) := by
  rintro z ⟨q,hq,rfl⟩
  have ne : W.path.getVert q≠x := by
    intro e
    have same := W.path_simple.getVert_injOn (hq.2.trans hj) hk (e.trans kx.symm)
    exact off (same ▸ hq)
  have good := (W.path_open_local _ (W.path.getVert_mem_support q)).1
  simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using good

theorem clipped_segment {a z : Site} {t : ℕ} {S : Set Site}
    (Wlk : Walk S a z) (openS : S ⊆ openSites (Function.update ω x false))
    (near : a∈boxAround x 1) (far : z∉boxAround x t) (ht : 1≤t) :
    ∃ B : OpenFlank (Function.update ω x false) x t, B.region=S∩boxAround x t := by
  obtain ⟨y,hy,hw⟩ := walk_first_hit_radius_prefix Wlk
    (show a∈boxAround x t from (show latticeDist x a≤1 from near).trans ht) far
  exact ⟨⟨_,a,y,inter_subset_inter openS Subset.rfl,near,hy,hw⟩,rfl⟩

theorem inward_segment {k t : ℕ} (kp : 0<k) (hk : k≤W.path.length)
    (kx : W.path.getVert k=x) (ht : 1≤t) (far : (0:Site)∉boxAround x t) :
    ∃ B : OpenFlank (Function.update ω x false) x t,
      B.region=(W.path.getVert '' Icc 0 (k-1))∩boxAround x t := by
  have e := W.path.adj_getVert_succ (show k-1<W.path.length by omega)
  rw [show k-1+1=k by omega,kx] at e
  have near : W.path.getVert (k-1)∈boxAround x 1 := adjacent_latticeDist_le_one (adjacent_symm e)
  have path := (walk_interval W.path (Nat.zero_le (k-1)) (show k-1≤W.path.length by omega)).symm
  rw [W.path.getVert_zero] at path
  exact clipped_segment path (W.open_segment (by omega) hk kx (by simp; omega)) near far ht

theorem outward_segment {k t : ℕ} (hk : k<W.path.length) (kx : W.path.getVert k=x)
    (ht : 1≤t) (far : W.target∉boxAround x t) :
    ∃ B : OpenFlank (Function.update ω x false) x t,
      B.region=(W.path.getVert '' Icc (k+1) W.path.length)∩boxAround x t := by
  have e := W.path.adj_getVert_succ hk
  rw [kx] at e
  have near : W.path.getVert (k+1)∈boxAround x 1 := adjacent_latticeDist_le_one e
  have path := walk_interval W.path (show k+1≤W.path.length by omega) le_rfl
  rw [W.path.getVert_length] at path
  exact clipped_segment path (W.open_segment le_rfl hk.le kx (by simp)) near far ht

include W in
theorem inward {t : ℕ} (hx : x≠0) (ht : 1≤t) (far : (0:Site)∉boxAround x t) :
    Nonempty (OpenFlank (Function.update ω x false) x t) := by
  obtain ⟨k,kp,hk,kx⟩ := W.index hx
  obtain ⟨B,_⟩ := W.inward_segment kp hk kx ht far
  exact ⟨B⟩

theorem open_pair {t : ℕ} (hx : x≠0) (ht : 1≤t)
    (nearOrigin : (0:Site)∉boxAround x t) (nearExit : W.target∉boxAround x t) :
    ∃ A B : OpenFlank (Function.update ω x false) x t, Disjoint A.region B.region := by
  obtain ⟨k,kp,hk,kx⟩ := W.index hx
  have hlt : k<W.path.length := by
    refine lt_of_le_of_ne hk ?_
    intro e
    rw [e,W.path.getVert_length] at kx
    exact nearExit (kx.symm ▸ (show x∈boxAround x t by simp [boxAround,latticeDist,siteRadius_zero]))
  obtain ⟨A,hA⟩ := W.inward_segment kp hk kx ht nearOrigin
  obtain ⟨B,hB⟩ := W.outward_segment hlt kx ht nearExit
  refine ⟨A,B,?_⟩
  rw [hA,hB]
  refine Set.disjoint_left.mpr ?_
  rintro w ⟨⟨i,hi,iew⟩,_⟩ ⟨⟨j,hj,jew⟩,_⟩
  have jEq := W.path_simple.getVert_injOn (hi.2.trans (by omega)) hj.2 (iew.trans jew.symm)
  have hi' := hi.2
  have hj' := hj.1
  omega

include W in
theorem closed_pair {t : ℕ} (ht : 1≤t) (far : (0:Site)∉boxAround x t) :
    TwoClosedArms (Function.update ω x false) x 1 t := by
  have near : (W.cycle.vertices∩boxAround x 0).Nonempty :=
    ⟨x,W.pivot_on_cycle,by simp [boxAround,latticeDist,siteRadius_zero]⟩
  exact twoClosedArms_of_separator ht (show t≤t from le_rfl) W.cycle near
    (W.cycle.exists_vertex_outside_pivotal_box W.surround far) (fun q h _ => W.cycle_closed q h)

end CircuitWitness
end Pivotal

#print axioms Pivotal.CircuitWitness.open_pair
#print axioms Pivotal.CircuitWitness.closed_pair

end
end KiwiLean.R404.Triangular

