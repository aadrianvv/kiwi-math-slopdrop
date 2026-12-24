import KiwiLean.R404.Dec23GPSViewCommonGraph

/-! A polygonal cover only needs to cover a true inner walk. Enlarging its
ambient board to include the rest of the *unmarked* patches preserves all
macroscopic overlap witnesses; any purported route still makes a physical
walk in their union. Thus no critical ensemble theorem is invoked on a
curved tube or on the global rasterized outer boundary. -/
noncomputable section
open Real Set Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J:Type*}

private theorem piece_mono {V U:Set Site} (sub:V⊆U) {P:J→Set Site} (d:J×Site):
    piece V P d⊆piece U P d:=fun _ W=>(show Walk (V∩P d.1) d.2 _ from W).mono (inter_subset_inter_left _ sub)

theorem joins_mono {V U:Set Site} (sub:V⊆U) (P:J→Set Site) (h:ℕ) {l r:J×Site}
    (E:joins V P h l r):joins U P h l r:=by
  obtain ⟨s,hs,old,x,hx,y,hy,d⟩:=E
  let S:=(U∩P l.1)∩P r.1
  have within: (V∩P l.1)∩P r.1⊆S:=inter_subset_inter_left _ (inter_subset_inter_left _ sub)
  have L:=piece_mono sub l (old (Walk.refl hs)).1
  have R:=piece_mono sub r (old (Walk.refl hs)).2
  have west:S⊆U∩P l.1:=inter_subset_left
  have east:S⊆U∩P r.1:=fun _ hz=>⟨hz.1.1,hz.2⟩
  refine ⟨s,within hs,?_,x,(show Walk ((V∩P l.1)∩P r.1) s x from hx).mono within,
    y,(show Walk ((V∩P l.1)∩P r.1) s y from hy).mono within,d⟩
  intro z Z
  exact ⟨(show Walk (U∩P l.1) l.2 s from L).trans ((show Walk S s z from Z).mono west),
    (show Walk (U∩P r.1) r.2 s from R).trans ((show Walk S s z from Z).mono east)⟩

private theorem named_mono {V U:Set Site} (sub:V⊆U) (P:J→Set Site) {h:ℕ} (d:J×Site)
    (vp:parent V P h (named V P d)) : parent U P h (named U P d):=by
  obtain ⟨s,hs,eq,x,hx,y,hy,dist⟩:=vp
  have start:s∈piece V P d:=by change s∈(named V P d).2;rw [eq];exact Walk.refl hs
  have root: d.2∈U∩P d.1 := (show Walk (U∩P d.1) d.2 s from piece_mono sub d start).1
  exact ⟨d.2,root,rfl,x,piece_mono sub d hx,y,piece_mono sub d hy,dist⟩

def reports {I:Type*} (U:Set Site) (A:I→Set Site) (P:J→Set Site) (large:Set Site→Prop):Prop:=
  ∃p:J×Set Site,observedParent U P large p ∧ ∀k,∃q:J×Set Site,observedParent U P large q ∧
    (A k∩q.2).Nonempty ∧ ReflTransGen (observedLink U P large) p q

theorem guarded_components {I:Type*} (V U O:Set Site) (A:I→Set Site) (P:J→Set Site) (pick:Site→J)
    (inside:V⊆U) (safe:∀j,U∩P j⊆O)
    (h:ℕ) (pos:0<h) (cover:∀x∈V,V∩boxAround x (h+1)⊆P (pick x))
    (i j:I) (gap:∀a∈A i,∀b∈A j,4*h≤latticeDist a b)
    (large:Set Site→Prop) (threshold:∀C,wide h C→large C):
    (common V A→ reports U A P large) ∧ (reports U A P large→common O A):=by
  have obs {q:J×Set Site} (hp:parent U P h q):observedParent U P large q:=by
    obtain ⟨s,hs,E,width⟩:=hp
    exact ⟨s,hs,E,threshold _ width⟩
  have raise {p q:J×Site} (E:joins V P h p q):observedLink U P large (named U P p) (named U P q):=by
    obtain ⟨a,b,s,hs,M,width⟩:=links_lift (joins_mono inside P h E)
    exact ⟨obs a,obs b,s,hs,M,threshold _ width⟩
  have walk {x y:Site} (W:Walk V x y) (far:2*h≤latticeDist x y):
      ReflTransGen (observedLink U P large) (named U P (pick x,x)) (named U P (pick y,y)):=
    ReflTransGen.lift (named U P) (fun _ _ E=>raise E) _ _ (((patch_graph V P pick h pos cover far).mp W).2)
  have anchor {x y:Site} (W:Walk V x y) (far:h≤latticeDist x y):observedParent U P large (named U P (pick x,x)):=
    obs (named_mono inside P _ (endpoint_spans pos cover W far))
  constructor
  · rintro ⟨x,_,H⟩
    obtain ⟨a,ma,xa⟩:=H i
    obtain ⟨b,mb,xb⟩:=H j
    have AB:=xa.symm.trans xb;have G:=gap a ma b mb
    refine ⟨_,anchor AB (by omega),?_⟩;intro k
    obtain ⟨z,hz,XZ⟩:=H k
    have AZ:=xa.symm.trans XZ;have BZ:=xb.symm.trans XZ
    have Z:z∈piece U P (pick z,z):=piece_mono inside _ (named_mem cover XZ.target_mem)
    have E:=latticeDist_triangle a z b;rw [latticeDist_comm z b] at E
    by_cases D:2*h≤latticeDist a z
    · exact ⟨_,anchor AZ.symm (by rw [latticeDist_comm];omega),⟨z,hz,Z⟩,walk AZ D⟩
    · exact ⟨_,anchor BZ.symm (by rw [latticeDist_comm];omega),⟨z,hz,Z⟩,(walk AB (by omega)).trans (walk BZ (by omega))⟩
  · rintro ⟨p,hp,H⟩
    have reach {q:J×Set Site} (Oq:observedParent U P large q) {u v:Site}
        (mu:u∈q.2) (mv:v∈q.2):Walk O u v:=by
      obtain ⟨s,_,eq,_⟩:=Oq;rw [eq] at mu mv
      exact ((show Walk (U∩P q.1) s u from mu).symm.trans mv).mono (safe _)
    have first:=hp
    obtain ⟨x,hx,eq,_⟩:=hp
    have xp:x∈p.2:=by rw [eq];exact Walk.refl hx
    refine ⟨x,safe _ hx,?_⟩;intro k;obtain ⟨q,_,⟨z,hz,zq⟩,R⟩:=H k
    have endp {r:J×Set Site} (T:ReflTransGen (observedLink U P large) p r):∀v∈r.2,Walk O x v:=by
      induction T with
      | refl=>exact fun _ hv=>reach first xp hv
      | tail _ E ih=>
        obtain ⟨_,hr,s,hs,M,_⟩:=E
        have pair:=M (Walk.refl hs);exact fun _ hv=>(ih _ pair.1).trans (reach hr pair.2 hv)
    exact ⟨z,hz,endp R z zq⟩

#print axioms joins_mono
#print axioms guarded_components
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
