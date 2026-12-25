import KiwiLean.R404.Dec23GPSClockOppositeOrder
import KiwiLean.R404.Dec23GPSClockLandingOrder
import KiwiLean.R404.Dec23GPSExteriorStarWinding
import KiwiLean.R404.TriangularShortcutClosedArms
import KiwiLean.R404.PivotalBox
import KiwiLean.R398.ArmDisk

/-! # Alternating sectors inside the Euclidean disk

Stop each ray at its first exterior site. The predecessor paths
of two rays of the same colour lie in different components of the
punctured open disk, by the winding argument on the six-cell star. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Clock GPSLocal
open KiwiLean.R398.Arm
open scoped Classical
variable {R : ℝ} {w u v : Config} {r b s t : ℕ}
open PlaneCell

def shade (R : ℝ) (w : Config) (c : Bool) :=
  {z : Site | euclideanRadius z < R ∧ z ≠ 0 ∧ w z = c}

structure Ends (R : ℝ) (w : Config) where
  direction : Fin 4 → Fin 6
  ordered : StrictMono direction
  first : Bool
  last : Fin 4 → Site
  exit : Fin 4 → Site
  far : ∀ i, R ≤ euclideanRadius (exit i)
  color : ∀ i, w (exit i) = parityColor first i
  edge : ∀ i, adjacent (last i) (exit i)
  distinct : Function.Injective exit
  link : ∀ i, Walk (shade R w (parityColor first i)) (neighbor (direction i)) (last i)

theorem disk_ends (rp : 1 < R) (hit : w ∈ alternating (diskExit R)) : Nonempty (Ends R w) := by
  obtain ⟨A⟩ := hit
  have stop (i) : ∃ x y, R ≤ euclideanRadius y ∧ y ∈ A.region i ∧ adjacent x y ∧
      Walk (shade R w (parityColor A.first i)) (neighbor (A.direction i)) x := by
    obtain ⟨z,far,path⟩ := A.reaches i
    let D := {q : Site | euclideanRadius q < R}
    have start : neighbor (A.direction i) ∈ D := (neighbor_near _).trans_lt rp
    rcases path.stay_or_first_exit start with full|⟨x,y,p,adj,reg,out⟩
    · exact ((show R ≤ euclideanRadius z from far).not_gt full.target_mem.2).elim
    exact ⟨x,y,le_of_not_gt out,reg,adj,p.mono (V:=shade R w (parityColor A.first i)) (fun _ hx => ⟨hx.2,A.colored i _ hx.1⟩)⟩
  choose x y far reg edge link using stop
  refine ⟨⟨A.direction,A.ordered,A.first,x,y,far,fun i => (A.colored _ _ (reg i)).2,edge,?_,link⟩⟩
  intro i j e
  by_contra ne
  exact disjoint_left.mp (A.disjoint ne) (reg i) (e.symm ▸ reg j)

namespace Ends
variable (A : Ends R w)

abbrev col (i : Fin 4) := parityColor A.first i
abbrev start (i : Fin 4) := neighbor (A.direction i)
def cluster (i : Fin 4) := {z | Walk (shade R w (A.col i)) (A.start i) z}

theorem separate (rp : 1 < R) {i j : Fin 4} (ne : i ≠ j) (same : A.col i = A.col j) :
    ¬Walk (shade R w (A.col i)) (A.start i) (A.start j) := by
  intro walk
  obtain ⟨m,large⟩ := exists_nat_gt (2*R)
  let V := insert (0:Site) (shade R w (A.col i))
  have small {x : Site} (h : x ∈ V) : euclideanRadius x < R := by
    rcases h with e|h
    · rw [e,euclideanRadius_zero];linarith
    exact h.1
  have room : V ⊆ boxAround 0 m := by
    intro x h
    change latticeDist 0 x ≤ m
    exact_mod_cast (show (latticeDist 0 x : ℝ) ≤ m by
      linarith only [PivotalAngle.box_metric x,small h,large])
  have coord (l : Fin 4) : A.start l = starRay 0 (bundleDir A.direction l) := by
    have H := clock_to_star 0 (bundleDir A.direction l)
    rw [zero_add,show bundleDir A.direction l+1=A.direction l by unfold bundleDir;omega] at H
    exact H
  have trip (k : Fin 4) (other : A.col k ≠ A.col i) :
      exteriorCell V 0 m (star 0 (bundleDir A.direction k)) := by
    have go : Walk Vᶜ (A.start k) (A.exit k) := by
      refine Walk.tail ?_ (A.edge k) (fun h => (A.far k).not_gt (small h))
      apply (A.link k).mono
      intro z hz h
      rcases h with e|h
      · exact hz.2.1 e
      exact other (hz.2.2.symm.trans h.2.2)
    have esc (x) (hx : x ∈ diskExit R) : ∃ y ∈ diskExit R,
        adjacent x y ∧ euclideanRadius x < euclideanRadius y := by
      obtain ⟨y,e,lt⟩ := outward x
      exact ⟨y,(show R ≤ euclideanRadius x from hx).trans lt.le,e,lt⟩
    obtain ⟨y,q,hy⟩ := escape (A.far k : A.exit k ∈ diskExit R) esc (2*m)
    have away : y ∉ boxAround 0 m := by
      intro h
      have low : (latticeDist 0 y : ℝ) ≤ m := Nat.cast_le.mpr h
      linarith only [hy,low,euclideanRadius_le_two_latticeDist_zero y]
    have path := go.trans (q.mono fun _ hz h => (small h).not_ge hz)
    obtain ⟨z,far,last⟩ := walk_first_hit_radius_prefix path
      (show latticeDist 0 (A.start k) ≤ m by
        apply (adjacent_latticeDist_le_one (neighbor_adjacent _)).trans
        exact_mod_cast (show (1:ℝ) ≤ m by linarith)) away
    apply exit_ray_exterior room far
    rw [← coord]
    exact last.mono inter_subset_left
  have base : (0:Site) ∈ V := mem_insert _ _
  have P : Walk (V \ {0}) (starRay 0 (bundleDir A.direction i)) (starRay 0 (bundleDir A.direction j)) := by
    rw [← coord,← coord]
    exact walk.mono (V:=V \ {0}) fun _ h => ⟨Or.inr h,h.2.1⟩
  obtain ⟨k,l,ck,cl,ord,cases⟩ := found A.direction A.ordered ne same
  rcases cases with H|H
  · exact exterior_no_path base ord (trip _ ck) (trip _ cl) H.1 H.2 P
  exact exterior_no_path base ord (trip _ ck) (trip _ cl) H.1 H.2 P.symm

theorem unique (rp : 1 < R) {i j : Fin 4} {x : Site}
    (l : x ∈ A.cluster i) (r : x ∈ A.cluster j) : i = j := by
  have a : Walk (shade R w (A.col i)) (A.start i) x := l
  have b : Walk (shade R w (A.col j)) (A.start j) x := r
  have eq := a.target_mem.2.2.symm.trans b.target_mem.2.2
  exact by_contra fun ne => A.separate rp ne eq (a.trans (eq ▸ b.symm))

include A in
theorem arms (rp : 1 < R) : w ∈ alternating (diskExit R) := by
  let W i := insert (A.exit i) (A.cluster i)
  have inside (i) (z) (h : z ∈ A.cluster i) : z ∈ shade R w (A.col i) :=
    Walk.target_mem h
  refine ⟨⟨A.direction,A.ordered,A.first,W,?_,?_,?_⟩⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro z (e|p) (f|q)
    · exact ne (A.distinct (e.symm.trans f))
    · exact (A.far i).not_gt (e ▸ (inside _ _ q).1)
    · exact (A.far j).not_gt (f ▸ (inside _ _ p).1)
    exact ne (A.unique rp p q)
  · rintro i z (e|p)
    · rw [e]
      refine ⟨?_,A.color i⟩
      intro h
      have := A.far i
      rw [h,euclideanRadius_zero] at this;linarith
    exact (inside _ _ p).2
  intro i
  refine ⟨A.exit i,A.far i,Walk.tail ?_ (A.edge i) (mem_insert ..)⟩
  exact ((A.link i).restrict_of_component (V:=W i) (fun _ h => Or.inr h)).mono inter_subset_right

end Ends
#print axioms Ends.arms
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge

namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Clock
open scoped Classical
variable {R : ℝ} {v : Config} {s : ℕ}
namespace Ends
variable (A : Ends R v)

theorem remote_last (near : 2*((s:ℝ)+1) < R) (i : Fin 4) :
    s < latticeDist 0 (A.last i) := by
  by_contra! h
  have hi := adjacent_euclideanRadius_le (A.edge i)
  have bd : (latticeDist 0 (A.last i) : ℝ) ≤ s := Nat.cast_le.mpr h
  linarith only [euclideanRadius_le_two_latticeDist_zero (A.last i),A.far i,hi,bd,near]

end Ends

def annulus (R : ℝ) (s : ℕ) :=
  {u : Config | ∃ v, EqOn u v (boxAround 0 s)ᶜ ∧ v ∈ alternating (diskExit R)}

#print axioms Ends.remote_last
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
