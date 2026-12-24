import KiwiLean.R404.Dec23GPSOverlapGraph

/-! Reconstruction discards ephemeral lattice seed names. Its vertices are
actual unlabelled macroscopic parent pieces; each edge is supplied by one
macroscopic child in the overlap wholly owned by both incident pieces.
The vertex set is finite for a finite set of windows in a finite frame. -/
noncomputable section
open Real Set Relation Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J:Type*}

def wide (h:ℕ) (C:Set Site):Prop:=∃v∈C,∃w∈C,h≤latticeDist v w
def parent (U:Set Site) (P:J→Set Site) (h:ℕ) (q:J×Set Site):Prop:=
  ∃s∈U∩P q.1, q.2=baseComponent (U∩P q.1) s ∧ wide h q.2
def link (U:Set Site) (P:J→Set Site) (h:ℕ) (p q:J×Set Site):Prop:=
  parent U P h p ∧ parent U P h q ∧ bigIn ((U∩P p.1)∩P q.1) h (p.2∩q.2)

theorem parent_walk {U:Set Site} {P:J→Set Site} {h:ℕ} {p:J×Set Site} (pr:parent U P h p)
    {x y:Site} (hx:x∈p.2) (hy:y∈p.2):Walk U x y:=by
  obtain ⟨s,_,eq,_⟩:=pr;rw [eq] at hx hy
  exact ((show Walk (U∩P p.1) s x from hx).symm.trans hy).mono inter_subset_left

def named (U:Set Site) (P:J→Set Site) (d:J×Site):J×Set Site:=(d.1,piece U P d)
theorem links_lift {U:Set Site} {P:J→Set Site} {h:ℕ} {l r:J×Site} (e:joins U P h l r):link U P h (named U P l) (named U P r):=by
  obtain ⟨s,hs,sub,v,hv,w,hw,d⟩:=e
  have mem:=sub (Walk.refl hs);have a:=sub hv;have b:=sub hw
  refine ⟨⟨l.2,(show Walk (U∩P l.1) l.2 s from mem.1).1,rfl,v,a.1,w,b.1,d⟩,
    ⟨r.2,(show Walk (U∩P r.1) r.2 s from mem.2).1,rfl,v,a.2,w,b.2,d⟩,s,hs,sub,v,hv,w,hw,d⟩

theorem endpoint_spans {U:Set Site} {P:J→Set Site} {pick:Site→J} {h:ℕ} (pos:0<h)
    (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x)) {x y:Site}
    (W:Walk U x y) (d:h≤latticeDist x y):parent U P h (named U P (pick x,x)):=by
  obtain ⟨k,dist,Q⟩:=(W.prefix_latticeDist pos).resolve_left (fun H=>d.not_gt H.1)
  have sub : U∩boxAround x h ⊆ U∩P (pick x) := fun z hz=>⟨hz.1,cover x W.1 ⟨hz.1,(show latticeDist x z≤h from hz.2).trans (Nat.le_succ h)⟩⟩
  have Q':Walk (U∩P (pick x)) x k:=Q.mono sub
  exact ⟨x,Q'.1,rfl,x,Walk.refl Q'.1,k,Q',dist.ge⟩

theorem names_connected {U:Set Site} {P:J→Set Site} {pick:Site→J} {h:ℕ} (pos:0<h)
    (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x)) {x y:Site}
    (W:Walk U x y) (gap:2*h≤latticeDist x y):
    ReflTransGen (link U P h) (named U P (pick x,x)) (named U P (pick y,y)):=by
  exact ReflTransGen.lift (named U P) (fun _ _ e=>links_lift e) _ _ (((patch_graph U P pick h pos cover gap).mp W).2)

theorem named_mem {U:Set Site} {P:J→Set Site} {pick:Site→J} {h:ℕ}
    (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x)) {x:Site} (hx:x∈U):x∈(named U P (pick x,x)).2:=
  Walk.refl ⟨hx,cover _ hx ⟨hx,by simp [boxAround,latticeDist_self]⟩⟩

/-- Handles arbitrary disconnected terminal sets A and Z, not just
preselected terminal lattice vertices. No equality comparing two
continuum pieces merely touching at a single point is used. -/
theorem parent_graph (U A Z:Set Site) (P:J→Set Site) (pick:Site→J)
    (h:ℕ) (pos:0<h) (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x))
    (far:∀x∈A,∀y∈Z,2*h≤latticeDist x y):
    paths U A Z ↔ ∃p q:J×Set Site,parent U P h p ∧ parent U P h q ∧
       (A∩p.2).Nonempty ∧ (Z∩q.2).Nonempty ∧ ReflTransGen (link U P h) p q:=by
  let F:=named U P
  constructor
  · rintro ⟨x,hx,y,hy,W⟩
    have gap:=far x hx y hy;have d:h≤latticeDist x y:=by omega
    obtain ⟨_,path⟩:=(patch_graph U P pick h pos cover gap).mp W
    have px:=endpoint_spans pos cover W d
    have py:=endpoint_spans pos cover W.symm (by simpa only [latticeDist_comm y x] using d)
    have lx:x∈(F (pick x,x)).2:=Walk.refl ⟨W.1,cover _ W.1 ⟨W.1,by simp [boxAround,latticeDist_self]⟩⟩
    have ly:y∈(F (pick y,y)).2:=Walk.refl ⟨W.target_mem,cover _ W.target_mem ⟨W.target_mem,by simp [boxAround,latticeDist_self]⟩⟩
    exact ⟨_,_,px,py,⟨x,hx,lx⟩,⟨y,hy,ly⟩,ReflTransGen.lift F (fun _ _ e=>links_lift e) _ _ path⟩
  · rintro ⟨p,q,hp,_,⟨x,xa,xp⟩,⟨y,yz,yq⟩,route⟩
    refine ⟨x,xa,y,yz,?_⟩
    have go {r:J×Set Site} (walk:ReflTransGen (link U P h) p r):∀z∈r.2,Walk U x z:=by
      induction walk with
      | refl=>exact fun _ hz=>parent_walk hp xp hz
      | tail _ e ih=>
        obtain ⟨_,pr,s,hs,sub,_⟩:=e
        have both:=sub (Walk.refl hs)
        exact fun _ hz=>(ih _ both.1).trans (parent_walk pr both.2 hz)
    exact go route y yq

/-- Only the finite collection of *actual* cluster sets is counted. -/
theorem finite_parents [Finite J] (U:Set Site) (fu:U.Finite) (P:J→Set Site) (h:ℕ):
    {q:J×Set Site|parent U P h q}.Finite:=by
  let f:=fun q:J×Site=>(q.1,piece U P q)
  apply (((Set.finite_univ: (Set.univ:Set J).Finite).prod fu).image f).subset
  rintro ⟨j,C⟩ ⟨s,hs,eq,_⟩
  exact ⟨(j,s),⟨Set.mem_univ _,hs.1⟩,Prod.ext rfl eq.symm⟩

#print axioms parent_graph
#print axioms finite_parents
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
