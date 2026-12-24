import KiwiLean.R404.Dec23GPSCommonTerminalGraph
import KiwiLean.R404.TriangularEuclideanDisk

/-! No change of the cluster-diameter convention in the critical prior.
Each observed parent or overlap is defined using its own physical notion
of a macroscopic cluster. It suffices that every axial h-span qualifies;
extra genuine components are harmless, since they carry real walks.
Thus a fixed positive *Euclidean* aperture can be used without assuming
the axial diameter distribution atom-free. -/
noncomputable section
open Real Set Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap

def observedParent {J:Type*} (U:Set Site) (P:J→Set Site) (large:Set Site→Prop) (p:J×Set Site):Prop:=
  ∃s∈U∩P p.1,p.2=baseComponent (U∩P p.1) s ∧ large p.2
def observedLink {J:Type*} (U:Set Site) (P:J→Set Site) (large:Set Site→Prop) (p q:J×Set Site):Prop:=
  observedParent U P large p ∧ observedParent U P large q ∧
  ∃s∈(U∩P p.1)∩P q.1,baseComponent ((U∩P p.1)∩P q.1) s⊆p.2∩q.2 ∧ large (baseComponent ((U∩P p.1)∩P q.1) s)

private theorem parent_sound {J:Type*} {U:Set Site} {P:J→Set Site} {large:Set Site→Prop}
    {p:J×Set Site} (obs:observedParent U P large p):parent U P 0 p:=by
  obtain ⟨s,hs,eq,_⟩:=obs
  refine ⟨s,hs,eq,s,?_,s,?_,Nat.zero_le _⟩ <;> rw [eq] <;> exact Walk.refl hs

theorem common_observed {I J:Type*} (U:Set Site) (A:I→Set Site) (P:J→Set Site) (pick:Site→J)
    (h:ℕ) (pos:0<h) (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x))
    (i j:I) (gap:∀a∈A i,∀b∈A j,4*h≤latticeDist a b)
    (large:Set Site→Prop) (threshold:∀C,wide h C→large C):
    common U A ↔ ∃p:J×Set Site,observedParent U P large p ∧ ∀k,∃q:J×Set Site,observedParent U P large q ∧
      (A k∩q.2).Nonempty ∧ ReflTransGen (observedLink U P large) p q:=by
  have parents {p:J×Set Site} (pr:parent U P h p):observedParent U P large p:=by
    obtain ⟨s,hs,eq,sz⟩:=pr;exact ⟨s,hs,eq,threshold _ sz⟩
  have links {p q:J×Set Site} (L:link U P h p q):observedLink U P large p q:=by
    obtain ⟨l,r,s,hs,sub,sz⟩:=L;exact ⟨parents l,parents r,s,hs,sub,threshold _ sz⟩
  constructor
  · intro H
    obtain ⟨p,hp,next⟩:=(common_component_graph U A P pick h pos cover i j gap).mp H
    refine ⟨p,parents hp,?_⟩;intro k
    obtain ⟨q,hq,hit,route⟩:=next k
    exact ⟨q,parents hq,hit,ReflTransGen.lift id (fun _ _ E=>links E) _ _ route⟩
  · rintro ⟨p,pp,next⟩
    have pr0:=parent_sound pp
    obtain ⟨x,hx,eq,_⟩:=pp
    have xp:x∈p.2:=by rw [eq];exact Walk.refl hx
    refine ⟨x,hx.1,?_⟩
    intro k
    obtain ⟨q,_,⟨z,hz,zq⟩,route⟩:=next k
    have go {r:J×Set Site} (W:ReflTransGen (observedLink U P large) p r):∀v∈r.2,Walk U x v:=by
      induction W with
      | refl=>exact fun _ hv=>parent_walk pr0 xp hv
      | tail _ E ih=>
        obtain ⟨_,hr,s,hs,sub,_⟩:=E
        have pair:=sub (Walk.refl hs);exact fun _ hv=>(ih _ pair.1).trans (parent_walk (parent_sound hr) pair.2 hv)
    exact ⟨z,hz,go route z zq⟩

def euclideanLarge (R η:ℝ) (C:Set Site):Prop:=∃x∈C,∃y∈C,η*R≤euclideanRadius (y-x)

theorem euclidean_observed {I J:Type*} (U:Set Site) (A:I→Set Site) (P:J→Set Site) (pick:Site→J)
    (h:ℕ) (pos:0<h) (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x))
    (i j:I) (gap:∀a∈A i,∀b∈A j,4*h≤latticeDist a b) {η R:ℝ} (cut:2*(η*R)≤(h:ℝ)):
    common U A ↔ ∃p:J×Set Site,observedParent U P (euclideanLarge R η) p ∧ ∀k,∃q:J×Set Site,
      observedParent U P (euclideanLarge R η) q ∧ (A k∩q.2).Nonempty ∧ ReflTransGen (observedLink U P (euclideanLarge R η)) p q:=by
  apply common_observed U A P pick h pos cover i j gap
  rintro C ⟨x,hx,y,hy,d⟩
  have sep:(h:ℝ)≤(siteRadius (y-x):ℝ):=by exact_mod_cast d
  exact ⟨x,hx,y,hy,by linarith only [cut,sep,latticeRadius_le_twice_euclidean (y-x)]⟩

#print axioms common_observed
#print axioms euclidean_observed
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
