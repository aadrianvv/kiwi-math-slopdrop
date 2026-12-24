import KiwiLean.R404.Dec23GPSMonotoneBalls
import KiwiLean.R404.TriangularArmIndependence

/-! Reconstruction in any bounded domain with holes from true critical
clusters in overlapping local patches. Consecutive patches along a long
lattice walk share an entire macroscopic child, not merely a point of
contact at which limiting critical clusters could touch. -/
noncomputable section
open Real Set Relation Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap

/-- Only geometric sets, not labels, are vertices. Finite parent patches
and a finite frame yield a finite diagram, however many times a path
visits the same patch. -/
def piece {J:Type*} (U:Set Site) (P:J→Set Site) (d:J×Site):Set Site:=baseComponent (U∩P d.1) d.2

def bigIn (U:Set Site) (h:ℕ) (K:Set Site):Prop:=
  ∃s∈U,baseComponent U s⊆K ∧ ∃v∈baseComponent U s,∃w∈baseComponent U s,h≤latticeDist v w

def joins {J:Type*} (U:Set Site) (P:J→Set Site) (h:ℕ) (a b:J×Site):Prop :=
  bigIn ((U∩P a.1)∩P b.1) h (piece U P a∩piece U P b)

/-- A positive overlap witness identifies the same global component
without a spurious identification of merely touching compact subsets. -/
theorem join_sound {J:Type*} {U:Set Site} {P:J→Set Site} {h:ℕ} {a b:J×Site} (E:joins U P h a b):
    Walk U a.2 b.2:=by
  obtain ⟨s,hs,sub,_⟩:=E
  obtain ⟨aS,bS⟩:=sub (Walk.refl hs)
  exact ((show Walk (U∩P a.1) a.2 s from aS).mono inter_subset_left).trans
    ((show Walk (U∩P b.1) b.2 s from bS).mono inter_subset_left).symm

/-- The selected patches need contain a ball only *relative to U*. In
particular a window intersecting a straight or corner boundary of a hole
does not count the forbidden sites in that hole. -/
theorem patch_graph {J:Type*} (U:Set Site) (P:J→Set Site) (pick:Site→J)
    (h:ℕ) (pos:0<h) (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x))
    {a b:Site} (gap:2*h≤latticeDist a b) :
    Walk U a b ↔ a∈U ∧ ReflTransGen (joins U P h) (pick a,a) (pick b,b):=by
  constructor
  · intro W;refine ⟨W.1,?_⟩
    have reach (x:Site) (toX:Walk U a x) :
        ∃y,latticeDist x y=h ∧ Walk (U∩boxAround x h) x y:=by
      have far {y:Site} (P:Walk U x y) (d:h≤latticeDist x y):= (P.prefix_latticeDist pos).resolve_left (fun H=>d.not_gt H.1)
      by_cases d:h≤latticeDist x a
      · exact far toX.symm d
      · have d2:=latticeDist_triangle a x b
        rw [latticeDist_comm a x] at d2
        exact far (toX.symm.trans W) (by omega)
    have step {x y:Site} (toX:Walk U a x) (ad:adjacent x y) (inY:y∈U):
        joins U P h (pick x,x) (pick y,y):=by
      obtain ⟨v,fv,Q⟩:=reach x toX
      let S:=(U∩P (pick x))∩P (pick y)
      have inX (k:Site) (hk:k∈U∩boxAround x h):k∈P (pick x):=
        cover x toX.target_mem ⟨hk.1,(show latticeDist x k≤h from hk.2).trans (Nat.le_succ h)⟩
      have inY' (k:Site) (hk:k∈U∩boxAround x h):k∈P (pick y):=by
        have d: latticeDist y k≤1+h:=(latticeDist_triangle y x k).trans
          (Nat.add_le_add (adjacent_latticeDist_le_one (adjacent_symm ad)) hk.2)
        exact cover _ inY ⟨hk.1,by change latticeDist y k≤h+1;omega⟩
      have sub0 : U∩boxAround x h ⊆ S := fun k hk=>⟨⟨hk.1,inX k hk⟩,inY' k hk⟩
      have child:Walk S x v:=Q.mono sub0
      have yOwn:y∈P (pick y):=cover _ inY ⟨inY,show latticeDist y y≤h+1 by simp [latticeDist_self]⟩
      have yx:Walk (U∩P (pick y)) y x:=(Walk.refl (U:=U∩P (pick y)) ⟨inY,yOwn⟩).tail (adjacent_symm ad) ⟨toX.target_mem,child.1.2⟩
      refine ⟨x,child.1,?_,x,Walk.refl child.1,v,child,fv.ge⟩
      intro z Z
      have subY : S⊆U∩P (pick y) := fun _ hz=>⟨hz.1.1,hz.2⟩
      exact ⟨(show Walk S x z from Z).mono inter_subset_left,
        yx.trans ((show Walk S x z from Z).mono subY)⟩
    have follow (z:Site) (path:ReflTransGen (fun v w=>adjacent v w ∧ w∈U) a z):
        ReflTransGen (joins U P h) (pick a,a) (pick z,z):=by
      induction path with
      | refl => exact .refl
      | tail trail next ih => exact ih.tail (step ⟨W.1,trail⟩ next.1 next.2)
    exact follow _ W.2
  · rintro ⟨ha,E⟩
    have get {p q:J×Site} (R:ReflTransGen (joins U P h) p q) (openP:p.2∈U):Walk U p.2 q.2:=by
      induction R with
      | refl=>exact Walk.refl openP
      | tail _ next ih=>exact ih.trans (join_sound next)
    exact get E ha

#print axioms patch_graph
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
