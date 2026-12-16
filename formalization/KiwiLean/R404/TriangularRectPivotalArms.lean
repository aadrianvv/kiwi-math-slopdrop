import KiwiLean.R404.TriangularRectPivotalPaths
import KiwiLean.R404.TriangularPivotalArmEvents

/-! # Four and three disjoint arms at a rectangular crossing pivot

All arm branches omit the pivotal vertex itself, so their colors
are read in the unmodified configuration. If only one of the
four endpoints is too near, the three remaining branches live
in the desired outer annulus (possibly after interchanging colors).
-/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Relation Function SimpleGraph
open KiwiLean.R404.Triangular.Pivotal
open scoped Classical
noncomputable section

structure ThroughPath (x : Site) (ω : Config) where
  start : Site
  stop : Site
  path : latticeWalkGraph.Walk start stop
  simple : path.IsPath
  through : x∈path.support
  openOff : ∀ q∈path.support, q≠x → q∈openSites ω

namespace ThroughPath

variable {x : Site} {ω : Config} (P : ThroughPath x ω)

theorem index : ∃ k, P.path.getVert k=x ∧ k≤P.path.length :=
  SimpleGraph.Walk.mem_support_iff_exists_getVert.mp P.through

theorem segment_open {i j k : ℕ} (hj : j≤P.path.length) (hk : k≤P.path.length)
    (kx : P.path.getVert k=x) (off : k∉Icc i j) :
    P.path.getVert '' Icc i j ⊆ openSites ω := by
  rintro z ⟨q,hq,rfl⟩
  apply P.openOff _ (P.path.getVert_mem_support q)
  intro e
  have E := P.simple.getVert_injOn (hq.2.trans hj) hk (e.trans kx.symm)
  exact off (E ▸ hq)

theorem clipped_segment {a z : Site} {t : ℕ} {S : Set Site}
    (Wlk : Walk S a z) (openS : S ⊆ openSites ω)
    (near : a∈boxAround x 1) (far : z∉boxAround x t) (ht : 1≤t) :
    ∃ B : OpenFlank ω x t, B.region=S∩boxAround x t := by
  obtain ⟨y,hy,hw⟩ := walk_first_hit_radius_prefix Wlk
    (show a∈boxAround x t from (show latticeDist x a≤1 from near).trans ht) far
  exact ⟨⟨_,a,y,inter_subset_inter openS Subset.rfl,near,hy,hw⟩,rfl⟩

theorem start_segment {k t : ℕ} (hk : k≤P.path.length) (kx : P.path.getVert k=x)
    (ht : 1≤t) (far : P.start∉boxAround x t) :
    ∃ B : OpenFlank ω x t, B.region=(P.path.getVert '' Icc 0 (k-1))∩boxAround x t := by
  have kp : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e,P.path.getVert_zero] at kx
    exact far (kx.symm ▸ (show x∈boxAround x t by simp [boxAround,latticeDist_self]))
  have e := P.path.adj_getVert_succ (show k-1<P.path.length by omega)
  rw [show k-1+1=k by omega,kx] at e
  have near : P.path.getVert (k-1)∈boxAround x 1 := adjacent_latticeDist_le_one (adjacent_symm e)
  have path := (Pivotal.walk_interval P.path (Nat.zero_le (k-1)) (show k-1≤P.path.length by omega)).symm
  rw [P.path.getVert_zero] at path
  exact clipped_segment path (P.segment_open (by omega) hk kx (by simp; omega)) near far ht

theorem stop_segment {k t : ℕ} (hk : k≤P.path.length) (kx : P.path.getVert k=x)
    (ht : 1≤t) (far : P.stop∉boxAround x t) :
    ∃ B : OpenFlank ω x t, B.region=(P.path.getVert '' Icc (k+1) P.path.length)∩boxAround x t := by
  have hlt : k<P.path.length := by
    refine lt_of_le_of_ne hk ?_
    intro e
    rw [e,P.path.getVert_length] at kx
    exact far (kx.symm ▸ (show x∈boxAround x t by simp [boxAround,latticeDist_self]))
  have e := P.path.adj_getVert_succ hlt
  rw [kx] at e
  have near : P.path.getVert (k+1)∈boxAround x 1 := adjacent_latticeDist_le_one e
  have path := Pivotal.walk_interval P.path (show k+1≤P.path.length by omega) le_rfl
  rw [P.path.getVert_length] at path
  exact clipped_segment path (P.segment_open le_rfl hk kx (by simp)) near far ht

theorem one_flank {t : ℕ} (ht : 1≤t) (far : P.start∉boxAround x t ∨ P.stop∉boxAround x t) :
    Nonempty (OpenFlank ω x t) := by
  obtain ⟨k,kx,hk⟩ := P.index
  rcases far with w|e
  · obtain ⟨A,_⟩ := P.start_segment hk kx ht w
    exact ⟨A⟩
  · obtain ⟨A,_⟩ := P.stop_segment hk kx ht e
    exact ⟨A⟩

theorem two_flanks {t : ℕ} (ht : 1≤t) (w : P.start∉boxAround x t) (e : P.stop∉boxAround x t) :
    ∃ A B : OpenFlank ω x t, Disjoint A.region B.region := by
  obtain ⟨k,kx,hk⟩ := P.index
  obtain ⟨A,hA⟩ := P.start_segment hk kx ht w
  obtain ⟨B,hB⟩ := P.stop_segment hk kx ht e
  refine ⟨A,B,?_⟩
  rw [hA,hB]
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨⟨i,hi,iew⟩,_⟩ ⟨⟨j,hj,jew⟩,_⟩
  have hi' := hi.2
  have hj' := hj.1
  have jEq := P.simple.getVert_injOn (hi.2.trans (by omega)) hj.2 (iew.trans jew.symm)
  omega

end ThroughPath

theorem flank_closed {ω : Config} {q : Site} (h : q∈openSites (R398.flipColors ω)) :
    ω q=false := by
  change (!ω q)=true at h
  exact Bool.eq_false_of_not_eq_true (fun hi => by rw [hi] at h; contradiction)

theorem closed_flanks_of_flip {ω : Config} {x : Site} {t : ℕ}
    (A B : OpenFlank (R398.flipColors ω) x t) (sep : Disjoint A.region B.region) :
    TwoClosedArms ω x 1 t :=
  ⟨A.region,B.region,A.source,B.source,A.target,B.target,sep,
    (fun _ q => ⟨flank_closed (A.good q).1,(A.good q).2⟩),
    (fun _ q => ⟨flank_closed (B.good q).1,(B.good q).2⟩),
    A.near,B.near,A.far,B.far,A.walk,B.walk⟩

theorem closed_flanks_in_flip {ω : Config} {x : Site} {t : ℕ}
    (A B : OpenFlank ω x t) (sep : Disjoint A.region B.region) :
    TwoClosedArms (R398.flipColors ω) x 1 t := by
  have move (C : OpenFlank ω x t) : C.region ⊆ {q | R398.flipColors ω q=false} ∩ boxAround x t := by
    intro q hq
    have H : ω q=true := (C.good hq).1
    exact ⟨by simp [R398.flipColors,H],(C.good hq).2⟩
  exact ⟨A.region,B.region,A.source,B.source,A.target,B.target,sep,move A,move B,
    A.near,B.near,A.far,B.far,A.walk,B.walk⟩

namespace CrossingPaths

variable {w h : ℕ} {x : Site} {ω : Config} (W : CrossingPaths w h x ω)

def whitePath : ThroughPath x ω :=
  ⟨W.l,W.r,W.white,W.whiteSimple,W.whiteThrough,fun q h e => (W.whiteTiles q h).2 e⟩

def blackPath : ThroughPath x (R398.flipColors ω) :=
  ⟨W.b,W.t,W.black,W.blackSimple,W.blackThrough,fun q h e => by
    change (!ω q)=true
    rw [(W.blackTiles q h).2 e]
    rfl⟩

theorem fourBox {t : ℕ} (ht : 1≤t) (l : W.l∉boxAround x t) (r : W.r∉boxAround x t)
    (b : W.b∉boxAround x t) (u : W.t∉boxAround x t) : FourBox ω x t := by
  obtain ⟨A,B,e⟩ := W.whitePath.two_flanks ht l r
  obtain ⟨G,H,f⟩ := W.blackPath.two_flanks ht b u
  exact join_closed (white_pair_bundle A B e) (closed_flanks_of_flip G H f)

theorem threeAnnulus_whiteShort {s t : ℕ} (hs : 2≤s) (hst : s≤t)
    (w : W.l∉boxAround x t ∨ W.r∉boxAround x t) (b : W.b∉boxAround x t)
    (u : W.t∉boxAround x t) : ThreeAnnulus ω x s t := by
  have ht : 1≤t := by omega
  obtain ⟨A⟩ := W.whitePath.one_flank ht w
  obtain ⟨G,H,f⟩ := W.blackPath.two_flanks ht b u
  obtain ⟨B⟩ := join_closed (white_single_bundle A) (closed_flanks_of_flip G H f)
  exact trim_bundle B hs hst

theorem threeAnnulus_blackShort {s t : ℕ} (hs : 2≤s) (hst : s≤t)
    (l : W.l∉boxAround x t) (r : W.r∉boxAround x t)
    (b : W.b∉boxAround x t ∨ W.t∉boxAround x t) : ThreeAnnulus (R398.flipColors ω) x s t := by
  have ht : 1≤t := by omega
  obtain ⟨A⟩ := W.blackPath.one_flank ht b
  obtain ⟨G,H,f⟩ := W.whitePath.two_flanks ht l r
  obtain ⟨B⟩ := join_closed (white_single_bundle A) (closed_flanks_in_flip G H f)
  exact trim_bundle B hs hst

end CrossingPaths

#print axioms CrossingPaths.fourBox
#print axioms CrossingPaths.threeAnnulus_whiteShort
#print axioms CrossingPaths.threeAnnulus_blackShort

end
end KiwiLean.R404.Triangular.RectPivotal

