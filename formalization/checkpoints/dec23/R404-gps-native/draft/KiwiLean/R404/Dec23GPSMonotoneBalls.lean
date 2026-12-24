import KiwiLean.R404.Dec23GPSNetworkSyntax
import KiwiLean.R404.TriangularContourBoxes

/-! A true monotone crossing after filling connected marked balls is read from
the *unmodified critical clusters*, not from connectivity in a domain with
random holes removed. No path is presumed simple and a background cluster can
touch arbitrarily many ports. Each port-to-port edge involves only one initial
cluster and there are no self edges. -/
noncomputable section
open Real Set Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork

/-- One-step collar; the equality option matters for a cluster already inside
the region about to be filled. -/
def collar (B:Set Site):Set Site := {z| ∃w∈B,z=w ∨ adjacent z w}

def fillBalls {I:Type*} (B:I→Set Site) (active:I→Bool):Set Site :=
  {z| ∃i:I,active i=true ∧ z∈B i}

def portNet {I:Type*} (B:I→Set Site) (U A Z:Set Site):Net I where
  direct:=decide (paths U A Z)
  start i:=decide (paths U A (collar (B i)))
  stop i:=decide (paths U (collar (B i)) Z)
  edge i j:=decide (i≠j ∧ paths U (collar (B i)) (collar (B j)))

/-- All terminal sets may be disconnected. Only background-colored terminal
vertices can start or terminate a crossing. Distinct balls have a positive
one-step gap; the same initial field and the same finite graph work for
every subset of fired balls. -/
theorem monotone_ball_graph {I:Type*} (B:I→Set Site) (anchor:I→Site)
    (connected:∀i z,z∈B i→Walk (B i) z (anchor i))
    (separate:∀i j u v,u∈B i→v∈B j→adjacent u v→i=j)
    (U A Z:Set Site)
    (left:∀i,Disjoint A (B i)) (right:∀i,Disjoint Z (B i))
    (active:I→Bool) :
    paths (U∪fillBalls B active) A Z ↔ (portNet B U A Z).accepts active := by
  let V:=U∪fillBalls B active
  let E:=fun i j:I=>(i≠j ∧ paths U (collar (B i)) (collar (B j))) ∧ active j=true
  let route (i:I):=∃k:I,active k=true ∧ paths U A (collar (B k)) ∧ ReflTransGen E k i
  have ball {i:I} (hi:active i=true): B i⊆V := fun z hz=>Or.inr ⟨i,hi,hz⟩
  have enter {i:I} {z:Site} (hi:active i=true) (openZ:z∈U) (near:z∈collar (B i)) :
      Walk V z (anchor i) := by
    obtain ⟨w,hw,eq|ad⟩:=near
    · exact eq ▸ (connected i w hw).mono (ball hi)
    · exact ((Walk.refl (U:=V) (Or.inl openZ)).tail ad (ball hi hw)).trans ((connected i w hw).mono (ball hi))
  simp only [Net.accepts,portNet,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ma,b,mb,W⟩
    have beginU:a∈U:=W.1.elim id fun ⟨i,_,atI⟩=>(disjoint_left.mp (left i) ma atI).elim
    let pref (z:Site) := Walk U a z ∨ ∃i:I,route i ∧
        (z∈B i ∨ ∃s∈collar (B i),Walk U s z)
    have carry (v:Site) (p:ReflTransGen (fun x y=>adjacent x y ∧ y∈V) a v):pref v := by
      induction p with
      | refl => exact Or.inl (Walk.refl beginU)
      | @tail x y _ step ih =>
        rcases step.2 with bg|⟨j,aj,yj⟩
        · rcases ih with front|⟨i,r,xi|⟨s,si,trail⟩⟩
          · exact Or.inl (front.tail step.1 bg)
          · exact Or.inr ⟨i,r,Or.inr ⟨y,⟨x,xi,Or.inr (adjacent_symm step.1)⟩,Walk.refl bg⟩⟩
          · exact Or.inr ⟨i,r,Or.inr ⟨s,si,trail.tail step.1 bg⟩⟩
        · have near:x∈collar (B j):=⟨y,yj,Or.inr step.1⟩
          have rj:route j:=by
            rcases ih with front|⟨i,r,xi|⟨s,si,trail⟩⟩
            · exact ⟨j,aj,⟨a,ma,x,near,front⟩,.refl⟩
            · exact separate i j x y xi yj step.1 ▸ r
            · by_cases eq:i=j
              · exact eq ▸ r
              · obtain ⟨k,ak,initial,trace⟩:=r
                exact ⟨k,ak,initial,trace.tail ⟨⟨eq,s,si,x,near,trail⟩,aj⟩⟩
          exact Or.inr ⟨j,rj,Or.inl yj⟩
    rcases carry b W.2 with direct|⟨j,⟨i,ai,front,trace⟩,jb|⟨s,sj,trail⟩⟩
    · exact Or.inl ⟨a,ma,b,mb,direct⟩
    · exact (disjoint_left.mp (right j) mb jb).elim
    · exact Or.inr ⟨i,j,ai,front,trace,s,sj,b,mb,trail⟩
  · rintro (⟨a,ha,b,hb,W⟩|⟨i,j,ai,⟨a,ha,s,si,front⟩,trace,t,tj,b,hb,back⟩)
    · exact ⟨a,ha,b,hb,W.mono subset_union_left⟩
    · have startV:Walk V a (anchor i):=(front.mono subset_union_left).trans (enter ai front.target_mem si)
      have walk (j:I) (p:ReflTransGen E i j):active j=true ∧ Walk V a (anchor j):=by
        induction p with
        | refl => exact ⟨ai,startV⟩
        | tail _ edge ih =>
          obtain ⟨_,u,ui,v,vj,W⟩:=edge.1
          exact ⟨edge.2,ih.2.trans ((enter ih.1 W.1 ui).symm.trans ((W.mono subset_union_left).trans (enter edge.2 W.target_mem vj)))⟩
      obtain ⟨aj,path⟩:=walk j trace
      exact ⟨a,ha,b,hb,path.trans ((enter aj back.1 tj).symm.trans (back.mono subset_union_left))⟩

/-- The measured geometric input: only the Hausdorff locations of genuine
original clusters of at least the separation scale are used. -/
def baseComponent (U:Set Site) (x:Site):Set Site:={z|Walk U x z}
def longHit (U:Set Site) (h:ℕ) (A B:Set Site):Prop:=
  ∃x:Site, (∃a∈A,a∈baseComponent U x) ∧ (∃b∈B,b∈baseComponent U x) ∧
    ∃v∈baseComponent U x,∃w∈baseComponent U x,h≤latticeDist v w

theorem path_iff_long (U A B:Set Site) (h:ℕ) (gap:∀a∈A,∀b∈B,h≤latticeDist a b) :
    paths U A B ↔ longHit U h A B := by
  constructor
  · rintro ⟨a,ma,b,mb,W⟩
    have Wa:Walk U a a:=Walk.refl W.1
    exact ⟨a,⟨a,ma,Wa⟩,⟨b,mb,W⟩,a,Wa,b,W,gap a ma b mb⟩
  · rintro ⟨x,⟨a,ma,Wa⟩,⟨b,mb,Wb⟩,_⟩
    exact ⟨a,ma,b,mb,(show Walk U x a from Wa).symm.trans Wb⟩

def macroPortNet {I:Type*} (B:I→Set Site) (U A Z:Set Site) (h:ℕ):Net I where
  direct:=decide (longHit U h A Z)
  start i:=decide (longHit U h A (collar (B i)))
  stop i:=decide (longHit U h (collar (B i)) Z)
  edge i j:=decide (i≠j ∧ longHit U h (collar (B i)) (collar (B j)))

def apart (h:ℕ) (A B:Set Site):Prop:=∀a∈A,∀b∈B,h≤latticeDist a b

private theorem same_net {I:Type*} {M N:Net I} (d:M.direct=N.direct) (s:M.start=N.start)
    (t:M.stop=N.stop) (e:M.edge=N.edge):M=N:=by
  cases M;cases N;simp_all

private theorem same_bool {P Q:Prop} [Decidable P] [Decidable Q] (e:P↔Q) : decide P=decide Q :=by
  by_cases a:P
  · simp [a,e.mp a]
  · simp [a,mt e.mpr a]

theorem separated_port_graph {I:Type*} (B:I→Set Site) (U A Z:Set Site) (h:ℕ)
    (az:apart h A Z) (atPort:∀i,apart h A (collar (B i))) (portZ:∀i,apart h (collar (B i)) Z)
    (distinct:∀i j,i≠j→apart h (collar (B i)) (collar (B j))) :
    portNet B U A Z=macroPortNet B U A Z h:=by
  apply same_net
  · exact same_bool (path_iff_long U A Z h az)
  · funext i;exact same_bool (path_iff_long U _ _ h (atPort i))
  · funext i;exact same_bool (path_iff_long U _ _ h (portZ i))
  · funext i j
    apply same_bool
    exact ⟨fun ⟨ne,P⟩=>⟨ne,(path_iff_long U _ _ h (distinct i j ne)).mp P⟩,
      fun ⟨ne,P⟩=>⟨ne,(path_iff_long U _ _ h (distinct i j ne)).mpr P⟩⟩

#print axioms monotone_ball_graph
#print axioms separated_port_graph
end KiwiLean.R404.Triangular.GPSNetwork
