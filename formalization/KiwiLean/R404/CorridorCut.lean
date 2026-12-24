import KiwiLean.R404.DiskCompare

/-! # Two branches from every vertex of a minimal passage

Only inclusion minimality of the support is needed. Deleting any
interior vertex separates the two endpoints into disjoint components,
each of which has a site adjacent to the deleted vertex. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open scoped Classical Topology
variable {A U : Set Site} {c x y z : Site} {r t : ℕ}

def Simple (U : Set Site) (x y : Site) :=
  Walk U x y ∧ ∀ z ∈ U, ¬Walk (U \ {z}) x y

theorem prune (finite : U.Finite) (w : Walk U x y) :
    ∃ V ⊆ U, Simple V x y := by
  let W := {V | V ⊆ U ∧ Walk V x y}
  have fin : W.Finite := finite.powerset.subset fun _ h => h.1
  obtain ⟨V,hV,minimal⟩ := Set.exists_min_image W Set.ncard fin ⟨U,Subset.rfl,w⟩
  refine ⟨V,hV.1,hV.2,fun z hz path => ?_⟩
  have lt : V \ {z} ⊂ V := ⟨sdiff_subset,fun h => (h hz).2 rfl⟩
  exact (Set.ncard_lt_ncard lt (finite.subset hV.1)).not_ge
    (minimal _ ⟨sdiff_subset.trans hV.1,path⟩)

structure Branch (A : Set Site) (c : Site) (r t : ℕ) where
  region : Set Site
  source : Site
  target : Site
  sub : region ⊆ A ∩ boxAround c t
  start : source ∈ boxAround c r
  stop : latticeDist c target = t
  path : Walk region source target

def reach (U : Set Site) (z x : Site) := {y | Walk (U \ {z}) x y}

theorem reach_subset : reach U z x ⊆ U := fun _ h => (Walk.target_mem h).1

private theorem single (step : r+1 ≤ t) (path : Walk U x z)
    (out : x ∉ boxAround c t) (hit : z ∈ boxAround c r) :
    Nonempty (Branch (reach U z x) c (r+1) t) := by
  have nz : x ∉ ({z} : Set Site) := by
    rintro (e : x ∈ ({z} : Set Site))
    rw [mem_singleton_iff.mp e] at out
    exact out ((show latticeDist c z ≤ r from hit).trans (by omega))
  rcases path.stay_or_first_exit (show x ∈ ({z} : Set Site)ᶜ from nz) with full|⟨a,b,p,e,_,n⟩
  · exact (full.target_mem.2 rfl).elim
  have eq : b = z := mem_singleton_iff.mp (not_not.mp n)
  subst b
  have near : latticeDist c a ≤ r+1 := (latticeDist_triangle c z a).trans
    (Nat.add_le_add (show latticeDist c z ≤ r from hit) (adjacent_latticeDist_le_one (adjacent_symm e)))
  have route : Walk (reach U z x) x a :=
    ((show Walk (U \ {z}) x a from p).restrict_of_component (V:=reach U z x)
      (fun _ q => q)).mono inter_subset_right
  obtain ⟨y,h,last⟩ := walk_first_hit_radius_prefix route.symm (near.trans step) out
  exact ⟨⟨_,a,y,Subset.rfl,near,h,last⟩⟩

theorem Simple.go (w : Simple U x y) (hz : z ∈ U) : Walk U x z := by
  by_contra miss
  apply w.2 _ hz
  exact (w.1.restrict_of_component (V:=U \ {z}) (fun a h =>
    ⟨h.target_mem,fun e => miss (mem_singleton_iff.mp e ▸ h)⟩)).mono inter_subset_right

theorem Simple.pair (w : Simple U x y) (step : r+1 ≤ t)
    (outX : x ∉ boxAround c t) (outY : y ∉ boxAround c t) (hz : z ∈ U)
    (hit : z ∈ boxAround c r) :
    ∃ P : Fin 2 → Branch U c (r+1) t, Disjoint (P 0).region (P 1).region := by
  have go := w.go hz
  obtain ⟨a⟩ := single step go outX hit
  obtain ⟨b⟩ := single step (w.1.symm.trans go) outY hit
  let turn {v} (h : Branch (reach U z v) c (r+1) t) : Branch U c (r+1) t :=
    ⟨_,_,_,h.sub.trans (inter_subset_inter reach_subset Subset.rfl),h.start,h.stop,h.path⟩
  refine ⟨![turn a,turn b],Set.disjoint_left.mpr fun p ha hb => ?_⟩
  exact w.2 _ hz ((show Walk (U \ {z}) x p from (a.sub ha).1).trans
    (Walk.symm (show Walk (U \ {z}) y p from (b.sub hb).1)))

#print axioms prune
#print axioms Simple.pair
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
