import KiwiLean.R404.Dec23GPSGuardedPatchWalk

/-! Reconstruction on matched *finite labels*. Each edge is a genuine
large component of an overlap; containing its root pins both whole parents
uniquely on the mesh. No inference from mere touching of two limit supports. -/
noncomputable section
open Real Set Relation Filter Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J I V E:Type*}

def observedChild (U:Set Site) (P:J→Set Site) (large:Set Site→Prop) (s:J×J×Set Site):Prop:=
  ∃x∈(U∩P s.1)∩P s.2.1,s.2.2=baseComponent ((U∩P s.1)∩P s.2.1) x ∧ large s.2.2

private theorem parent_equal {U:Set Site} {P:J→Set Site} {large:Set Site→Prop}
    {p q:J×Set Site} (a:observedParent U P large p) (b:observedParent U P large q)
    (same:p.1=q.1) {s:Site} (hp:s∈p.2) (hq:s∈q.2):p=q:=by
  obtain ⟨i,S⟩:=p;obtain ⟨j,T⟩:=q
  change i=j at same;subst j
  obtain ⟨x,_,e,_⟩:=a;obtain ⟨y,_,f,_⟩:=b
  change S=baseComponent (U∩P i) x at e;change T=baseComponent (U∩P i) y at f
  subst S;subst T
  have join:Walk (U∩P i) x y:=(show Walk _ _ s from hp).trans (show Walk _ _ s from hq).symm
  apply congrArg (Prod.mk i);ext z;exact ⟨fun h=>join.symm.trans h,fun h=>join.trans h⟩

def sameEdge (left right:E→V) (a b:V):Prop:=∃k,left k=a ∧ right k=b
def finiteRead (left right:E→V) (hit:I→V→Prop):Prop:=
  ∃v,∀i,∃w,hit i w ∧ ReflTransGen (sameEdge left right) v w

/-- All input equalities before convergence are ordinary enumerations and
literal whole-child inclusions inside two parent patches. -/
theorem report_indexed (U:Set Site) (A:I→Set Site) (P:J→Set Site) (large:Set Site→Prop)
    (parent:V→J×Set Site) (inject:Injective parent) (child:E→J×J×Set Site)
    (parents:∀p,observedParent U P large p↔∃v,parent v=p)
    (children:∀c,observedChild U P large c↔∃e,child e=c)
    (left right:E→V)
    (own:∀e,(parent (left e)).1=(child e).1 ∧ (parent (right e)).1=(child e).2.1 ∧
      (child e).2.2⊆(parent (left e)).2 ∩ (parent (right e)).2):
    reports U A P large ↔ finiteRead left right (fun i v=>(A i∩(parent v).2).Nonempty):=by
  have par (v:V):observedParent U P large (parent v):=(parents _).mpr ⟨v,rfl⟩
  have ch (e:E):observedChild U P large (child e):=(children _).mpr ⟨e,rfl⟩
  have forward {a b:V} (edge:sameEdge left right a b):observedLink U P large (parent a) (parent b):=by
    obtain ⟨e,rfl,rfl⟩:=edge
    obtain ⟨L,R,inc⟩:=own e;obtain ⟨s,hs,S,big⟩:=ch e
    refine ⟨par _,par _,s,?_,?_,?_⟩
    · simpa only [L,R] using hs
    · simpa only [L,R,←S] using inc
    · simpa only [L,R,←S] using big
  have backward {a:J×Set Site} {b:J×Set Site} (edge:observedLink U P large a b):
      ∃e,parent (left e)=a ∧ parent (right e)=b:=by
    obtain ⟨pa,pb,s,hs,S,big⟩:=edge
    let C:=baseComponent ((U∩P a.1)∩P b.1) s
    obtain ⟨e,eq⟩:=(children (a.1,b.1,C)).mp ⟨s,hs,rfl,big⟩
    obtain ⟨L,R,inc⟩:=own e
    rw [eq] at L R inc
    have root:s∈C:=Walk.refl hs
    exact ⟨e,parent_equal (par _) pa L (inc root).1 (S root).1,
      parent_equal (par _) pb R (inc root).2 (S root).2⟩
  constructor
  · rintro ⟨p,hp,H⟩
    obtain ⟨s,rfl⟩:=(parents _).mp hp
    refine ⟨s,?_⟩;intro i
    obtain ⟨q,_,hit,reach⟩:=H i
    have pull {p':J×Set Site} (trail:ReflTransGen (observedLink U P large) (parent s) p'):
        ∃w,parent w=p' ∧ ReflTransGen (sameEdge left right) s w:=by
      induction trail with
      | refl=>exact ⟨s,rfl,.refl⟩
      | tail _ edge ih=>
        obtain ⟨v,eq,r⟩:=ih
        obtain ⟨e,west,east⟩:=backward edge
        exact ⟨right e,east,r.tail ⟨e,inject (west.trans eq.symm),rfl⟩⟩
    obtain ⟨w,eq,pullback⟩:=pull reach
    exact ⟨w,by simpa only [eq] using hit,pullback⟩
  · rintro ⟨s,H⟩;refine ⟨parent s,par _,?_⟩;intro i
    obtain ⟨w,y,reach⟩:=H i
    exact ⟨parent w,par _,y,ReflTransGen.lift parent (fun _ _ h=>forward h) _ _ reach⟩

#print axioms report_indexed
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
