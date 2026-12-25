import KiwiLean.R404.RingSpanningComponents
import KiwiLean.R404.TriangularPivotalCircuit
/-! # A genuine spare arm from a same-colour cap in arbitrary observation sets
The sets need not be rectangles or metric balls. Introducing connected source
patches lets a curved-wall gate keep its *exact same* long-arm event. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404 KiwiLean.R404.Triangular KiwiLean.R404.Triangular.Pivotal
open scoped Classical
def contactPad (E:Set Site):Set Site:={x|x∈E ∨ ∃z∈E,adjacent x z}
def innerLedge (V K:Set Site):Set Site:={u|u∈K ∧ ∃v∈V,v∉K ∧ adjacent u v}
private theorem force_port_walk {V E F S:Set Site} {ω:Config} {x y:Site}
    (xe:x∈E) (yf:y∈F) (inside:S⊆openSites ω∩V) (walk:Walk S x y):ColorForces S ω (roomPortCross V E F):=by
  intro ν he
  refine ⟨x,xe,y,yf,walk.mono ?_⟩
  intro z hz; exact ⟨(he hz).trans (inside hz).1,(inside hz).2⟩
private structure CapBranch (ω:Config) (V K:Set Site) (z:Site) (S:Set Site):Prop where
  inside:S⊆(openSites ω∩V)∩K
  conn:∀x∈S,Walk S z x
  endpt:∃x∈S,x∈innerLedge V K
private theorem cap_branch {ω:Config} {V K S:Set Site} {x z:Site}
    (inside:S⊆openSites ω∩V) (near:z∈K) (out:x∉K) (run:Walk S z x):
    ∃A⊆S,CapBranch ω V K z A:=by
  rcases run.stay_or_first_exit near with stays|⟨u,v,track,step,vin,vout⟩
  · exact (out (Walk.target_mem stays).2).elim
  let A:={u|Walk (S∩K) z u}
  refine ⟨A,fun _ hu=>(Walk.target_mem hu).1,fun _ hu=>⟨inside (Walk.target_mem hu).1,(Walk.target_mem hu).2⟩,
    fun x hx=>(Walk.restrict_of_component hx (V:=A) fun _ h=>h).mono inter_subset_right,u,track,?_⟩
  exact ⟨(Walk.target_mem track).2,v,(inside vin).2,vout,step⟩
private theorem CapBranch.spare {ω:Config} {V K E U:Set Site} {z:Site}
    (B:CapBranch ω V K z U) (near:z∈E) (safe:Disjoint E (innerLedge V K)):
    ColorForces (U\{z}) ω (roomPortCross V (contactPad E) (innerLedge V K)):=by
  obtain ⟨x,hx,far⟩:=B.endpt
  have off:x∈({z}:Set Site)ᶜ:=by
    intro eq;change x=z at eq;subst x;exact disjoint_left.mp safe near far
  rcases (B.conn x hx).symm.stay_or_first_exit off with stay|⟨u,v,w,e,_,hv⟩
  · exact ((Walk.target_mem stay).2 rfl).elim
  have vz:v=z:=by simpa using hv
  subst v
  exact force_port_walk (.inr ⟨z,near,e⟩) far (fun _ h=>(B.inside h.1).1) w.symm
private theorem word_fork {ω:Config} {V E F K L R:Set Site} {z:Site}
    (near:z∈E) (safe:Disjoint E (innerLedge V K)) (away:Disjoint F K)
    (l:CapBranch ω V K z L) (r:CapBranch ω V K z R)
    (share:∀i∈L,i∈R→i=z) (long:ω∈roomPortCross V E F):
    ω∈disjointColorOccurrence (roomPortCross V E F) (roomPortCross V (contactPad E) (innerLedge V K)):=by
  obtain ⟨a,ha,b,hb,w⟩:=long
  let T:=(openSites ω∩V)∩(L∪R)ᶜ
  have off:b∈(L∪R)ᶜ:=by
    intro member;exact disjoint_left.mp away hb (member.elim (fun h=>(l.inside h).2) (fun h=>(r.inside h).2))
  have dl:Disjoint T (R\{z}):=disjoint_left.mpr fun _ h hr=>h.2 (.inr hr.1)
  have join {X Y:Set Site} (P:CapBranch ω V K z X) (Q:CapBranch ω V K z Y)
      (inter:∀u∈X,u∈Y→u=z) (outside:Disjoint T (Y\{z})) {u v:Site}
      (walk:Walk T b u) (edge:adjacent u v) (hit:v∈X):
      ω∈disjointColorOccurrence (roomPortCross V E F) (roomPortCross V (contactPad E) (innerLedge V K)):=by
    have line:Walk (T∪X) b v:=(walk.mono subset_union_left).tail edge (.inr hit)
    have sub:T∪X⊆openSites ω∩V:=union_subset inter_subset_left (fun _ hx=>(P.inside hx).1)
    exact ⟨T∪X,Y\{z},disjoint_union_left.mpr ⟨outside,disjoint_left.mpr (fun i hi hs=>hs.2 (inter i hi hs.1))⟩,
      force_port_walk near hb sub (((P.conn v hit).mono subset_union_right).trans line.symm),Q.spare near safe⟩
  rcases w.symm.stay_or_first_exit off with stay|⟨u,v,path,step,_,hit⟩
  · exact ⟨T,R\{z},dl,force_port_walk ha hb inter_subset_left stay.symm,r.spare near safe⟩
  rcases (show v∈L∪R from not_not.mp hit) with left|right
  · exact join l r share dl path step left
  exact join r l (fun i hi hj=>share i hj hi) (disjoint_left.mpr fun _ h hl=>h.2 (.inl hl.1)) path step right
theorem rough_cap_spare {V E F K:Set Site} {ω:Config} {a b:Site} {p:latticeWalkGraph.Walk a b}
    (simple:p.IsPath) (left:a∉K) (right:b∉K) (inside:∀v∈p.support,v∈openSites ω∩V)
    (fine:E⊆K) (safe:Disjoint E (innerLedge V K)) (away:Disjoint F K)
    (touch:∃z∈p.support,z∈E) (long:ω∈roomPortCross V E F):
    ω∈disjointColorOccurrence (roomPortCross V E F) (roomPortCross V (contactPad E) (innerLedge V K)):=by
  obtain ⟨z,mem,ne⟩:=touch
  obtain ⟨k,ak,bound⟩:=SimpleGraph.Walk.mem_support_iff_exists_getVert.mp mem
  have l:=(walk_interval p (Nat.zero_le k) bound).symm
  have r:=walk_interval p bound le_rfl
  rw [ak,p.getVert_zero] at l
  rw [ak,p.getVert_length] at r
  obtain ⟨X,hx,L⟩:=cap_branch (ω:=ω) (V:=V) (by rintro _ ⟨i,_,rfl⟩;exact inside _ (p.getVert_mem_support i)) (fine ne) left l
  obtain ⟨Y,hy,R⟩:=cap_branch (ω:=ω) (V:=V) (by rintro _ ⟨i,_,rfl⟩;exact inside _ (p.getVert_mem_support i)) (fine ne) right r
  refine word_fork ne safe away L R ?_ long
  intro i hi hj
  obtain ⟨s,hs,eq⟩:=hx hi
  obtain ⟨t,ht,eq'⟩:=hy hj
  have st:=simple.getVert_injOn (hs.2.trans bound) ht.2 (eq.trans eq'.symm)
  exact eq.symm.trans ((congrArg p.getVert (le_antisymm hs.2 (st.symm ▸ ht.1))).trans ak)
#print axioms rough_cap_spare
end KiwiLean.R398.Arm.Transform.Stop.Peel
