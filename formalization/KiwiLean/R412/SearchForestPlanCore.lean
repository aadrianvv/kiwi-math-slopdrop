import KiwiLean.R412.SearchForestProbes
import KiwiLean.R412.SearchForestRoundsCharge

/-! A constructive primitive-visit trace for the genuine low-stretch split,
including all nested distance, boundary, radius and vertex queries. -/
set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone Stretch.Cone.Run
variable {X J:Type} [DecidableEq X]

abbrev EdgeQ (X:Type) := X→X→Bool×ℕ
abbrev RankQ (X:Type) := X→ℕ×ℕ
def edgeVal (e:EdgeQ X) : Adj X := fun x y=>(e x y).1
def rVal (r:RankQ X) (x:X) := (r x).1
def farTest (xs:List X) (S:Finset X) (r:RankQ X) (x:X) :=
  let q:=r x; let m:=membersQ xs S
  let t:=allQ (fun u=>let a:=r u; (decide (a.1≤q.1),a.2+1)) m.1
  (decide (x∈S) && t.1,q.2+t.2+m.2+S.card+4)
def parentTest (e:EdgeQ X) (S:Finset X) (r:RankQ X) (x y:X) :=
  let a:=r x; let b:=r y; let c:=e x y
  (decide (y∈S ∧ c.1=true ∧ b.1+1=a.1),a.2+b.2+c.2+S.card+6)
def tipTest (e:EdgeQ X) (xs:List X) (U A:Finset X) (r:RankQ X) (t:ℕ) (z:X) :=
  let q:=r z; let m:=membersQ xs A; let v:=anyQ (e z) m.1
  (decide (z∈U ∧ q.1=t+1) && v.1,q.2+v.2+m.2+U.card+5)
def linkTest (e:EdgeQ X) (A:Finset X) (z y:X) :=
  let a:=e z y
  (decide (y∈A ∧ a.1=true),a.2+A.card+3)
def farQ (xs:List X) (S:Finset X) (o:X) (r:RankQ X) := firstQ (farTest xs S r) o xs
def parentQ (e:EdgeQ X) (xs:List X) (S:Finset X) (x:X) (r:RankQ X) := firstQ (parentTest e S r x) x xs
def tipQ (e:EdgeQ X) (xs:List X) (U:Finset X) (o:X) (r:RankQ X) (t:ℕ) (A:Finset X) :=
  firstQ (tipTest e xs U A r t) o xs
def linkQ (e:EdgeQ X) (xs:List X) (A:Finset X) (z:X) := firstQ (linkTest e A z) z xs
theorem farQ_value (xs:List X) (hv:∀u,u∈xs) (S:Finset X) (o:X) (r:RankQ X) :
    (farQ xs S o r).1=deepest xs S o (fun u=>(r u).1) := by
  rw [farQ,firstQ_value,deepest]; congr 1; funext x
  apply Bool.eq_iff_iff.mpr
  simp [farTest,allQ_iff,membersQ_mem xs hv]
theorem parentQ_value (e:EdgeQ X) (xs:List X) (S:Finset X) (x:X) (r:RankQ X) :
    (parentQ e xs S x r).1=parent (fun a b=>(e a b).1) xs S x (fun u=>(r u).1) := by
  rw [parentQ,firstQ_value]; rfl
theorem tipQ_value (e:EdgeQ X) (xs:List X) (hv:∀u,u∈xs) (U:Finset X) (o:X) (r:RankQ X) (t:ℕ) (A:Finset X) :
    (tipQ e xs U o r t A).1=tip (fun a b=>(e a b).1) xs U o (fun u=>(r u).1) t A := by
  rw [tipQ,firstQ_value,tip]; congr 1; funext z
  apply Bool.eq_iff_iff.mpr
  simp [tipTest,anyQ_iff,membersQ_mem xs hv,and_assoc]
theorem linkQ_value (e:EdgeQ X) (xs:List X) (A:Finset X) (z:X) :
    (linkQ e xs A z).1=link (fun a b=>(e a b).1) xs A z := by rw [linkQ,firstQ_value]; rfl

def selectCell (n b c:ℕ) := n*(b+c+6)+n*(n+3)+2*b+2*c+3*n+15
def selectWork (n b c:ℕ) := n*(selectCell n b c+2)+1
variable [Fintype X]

theorem farQ_work (xs:List X) (hv:xs.length=Fintype.card X) (S:Finset X) (o:X)
    (r:RankQ X) (b c:ℕ) (hr:∀x,(r x).2≤b) :
    (farQ xs S o r).2≤selectWork (Fintype.card X) b c := by
  unfold farQ selectWork; rw [←hv]; apply firstQ_work; intro x
  have ha:=allQ_work (fun u=>let a:=r u; (decide (a.1≤(r x).1),a.2+1)) (b+1)
    (fun u=>Nat.add_le_add_right (hr u) 1) (membersQ xs S).1
  have hs : S.card ≤ xs.length := hv ▸ S.card_le_univ
  have hw:=Nat.mul_le_mul_left xs.length (show S.card+3≤xs.length+3 by omega)
  have hm:=Nat.mul_le_mul (membersQ_size xs S) (show b+1+2≤b+c+6 by omega)
  have hx:=hr x
  change (r x).2+_+(xs.length*(S.card+3)+1)+S.card+4≤_
  unfold selectCell; omega
theorem parentQ_work (e:EdgeQ X) (xs:List X) (hv:xs.length=Fintype.card X) (S:Finset X) (x:X)
    (r:RankQ X) (b c:ℕ) (hr:∀u,(r u).2≤b) (he:∀u v,(e u v).2≤c) :
    (parentQ e xs S x r).2≤selectWork (Fintype.card X) b c := by
  unfold parentQ selectWork; rw [←hv]; apply firstQ_work; intro y
  have hs : S.card ≤ xs.length := hv ▸ S.card_le_univ
  have hx:=hr x; have hy:=hr y; have hxy:=he x y
  change (r x).2+(r y).2+(e x y).2+S.card+6≤_
  unfold selectCell; omega
theorem tipQ_work (e:EdgeQ X) (xs:List X) (hv:xs.length=Fintype.card X) (U:Finset X) (o:X)
    (r:RankQ X) (t:ℕ) (A:Finset X) (b c:ℕ) (hr:∀x,(r x).2≤b) (he:∀x y,(e x y).2≤c) :
    (tipQ e xs U o r t A).2≤selectWork (Fintype.card X) b c := by
  unfold tipQ selectWork; rw [←hv]; apply firstQ_work; intro z
  have ha:=anyQ_work (e z) c (he z) (membersQ xs A).1
  have hs : A.card ≤ xs.length := hv ▸ A.card_le_univ
  have hu : U.card ≤ xs.length := hv ▸ U.card_le_univ
  have hw:=Nat.mul_le_mul_left xs.length (show A.card+3≤xs.length+3 by omega)
  have hm:=Nat.mul_le_mul (membersQ_size xs A) (show c+3≤b+c+6 by omega)
  have hx:=hr z
  change (r z).2+_+(xs.length*(A.card+3)+1)+U.card+5≤_
  unfold selectCell; omega
theorem linkQ_work (e:EdgeQ X) (xs:List X) (hv:xs.length=Fintype.card X) (A:Finset X) (z:X) (b c:ℕ)
    (he:∀x y,(e x y).2≤c) : (linkQ e xs A z).2≤selectWork (Fintype.card X) b c := by
  unfold linkQ selectWork; rw [←hv]; apply firstQ_work; intro y
  have hs : A.card ≤ xs.length := hv ▸ A.card_le_univ
  have hy:=he z y
  change (e z y).2+A.card+3≤_
  unfold selectCell; omega
def inducedQ (e:EdgeQ X) (U:Finset X) (x y:X) :=
  let v:=e x y
  (decide (x∈U ∧ y∈U ∧ v.1=true),v.2+2*U.card+4)
omit [Fintype X] in
theorem inducedQ_val (e:EdgeQ X) (U:Finset X) : edgeVal (inducedQ e U)=restrict (edgeVal e) U := rfl
theorem inducedQ_work (e:EdgeQ X) (U:Finset X) (c:ℕ) (he:∀x y,(e x y).2≤c) (x y:X) :
    (inducedQ e U x y).2≤c+2*Fintype.card X+4 := by
  have hn:=U.card_le_univ; have hx:=he x y
  change (e x y).2+2*U.card+4≤_; omega
def rankQ (e:EdgeQ X) (c:ℕ) (xs:List X) (o x:X) :=
  let t:=BFSWork.distance (edgeVal e) xs o x
  (t.1,t.2*(c+1))
def rankCost (n c:ℕ) := 4*(n+2)^4*(c+1)
theorem rankQ_val (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (o:X) :
    rVal (rankQ e c xs o)=rank (edgeVal e) o := funext (BFSWork.distance_value _ _ hv o)
theorem rankQ_work (e:EdgeQ X) (c:ℕ) (xs:List X) (hl:xs.length=Fintype.card X) (o x:X) :
    (rankQ e c xs o x).2≤rankCost (Fintype.card X) c := by
  have h:=BFSWork.table_work (edgeVal e) xs [(o,x)] hl
  have hd : (BFSWork.distance (edgeVal e) xs o x).2+1≤4*(Fintype.card X+2)^4 := by
    simpa only [BFSWork.table,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,Nat.one_mul] using h
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
def centerQ (xs:List X) (S:Finset X) (r:RankQ X) (t:ℕ) :=
  maskQ xs (fun x=>let a:=r x; (decide (a.1≤t),a.2+1)) S
omit [Fintype X] in
theorem centerQ_val (xs:List X) (hv:∀u,u∈xs) (S:Finset X) (r:RankQ X) (t:ℕ) :
    (centerQ xs S r t).1=central S (rVal r) t := by
  rw [centerQ,maskQ_value xs hv,central]; apply Finset.filter_congr; intro x _
  change (decide ((r x).1≤t)=true) ↔ (r x).1≤t
  simp
def maskCost (n b:ℕ) := n*(b+n+3)+n*(n+3)+2
theorem maskQ_uniform (xs:List X) (hl:xs.length=Fintype.card X) (p:X→Bool×ℕ) (b:ℕ)
    (hp:∀x,(p x).2≤b) (S:Finset X) : (maskQ xs p S).2≤maskCost (Fintype.card X) b := by
  have h:=maskQ_work xs p b hp S; rw [hl] at h
  have hx:=Nat.mul_le_mul_left (Fintype.card X) (Nat.add_le_add_right S.card_le_univ 3)
  unfold maskCost; omega
theorem centerQ_work (xs:List X) (hl:xs.length=Fintype.card X) (S:Finset X) (r:RankQ X) (t b:ℕ)
    (hr:∀x,(r x).2≤b) : (centerQ xs S r t).2≤maskCost (Fintype.card X) (b+1) :=
  maskQ_uniform xs hl _ _ (fun x=>Nat.add_le_add_right (hr x) 1) S

def wedgePred (rq:RankQ X) (r:RankQ X) (rz i:ℕ) (outer:List X) (x:X) :=
  let a:=BFSWork.seen x outer; let d:=rq x; let v:=r x
  (a.1 && decide (d.1+rz≤v.1+2*i),a.2+d.2+v.2+6)
def wedgeQ (e:EdgeQ X) (c:ℕ) (xs:List X) (U:Finset X) (z:X) (r:RankQ X) (i:ℕ) :=
  let n:=Fintype.card X; let a:=inducedQ e U; let u:=c+2*n+4
  let t:=BFSWork.layer (edgeVal a) xs z n; let q:=r z
  let v:=maskQ xs (wedgePred (rankQ a u xs z) r q.1 i t.1) U
  (v.1,t.2*(u+1)+q.2+v.2+5)
theorem wedgeQ_val (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (U:Finset X) (z:X) (r:RankQ X) (i:ℕ) :
    (wedgeQ e c xs U z r i).1=cone (edgeVal e) U z (rVal r) i := by
  change (maskQ xs _ U).1=_
  rw [maskQ_value xs hv,cone]; apply Finset.filter_congr; intro x _
  simp [wedgePred,BFSWork.seen_ok,BFSWork.layer_ok _ xs hv,rankQ,BFSWork.distance_value _ xs hv,inducedQ_val,rVal]
def wedgeCost (n b c:ℕ) :=
  let u:=c+2*n+4
  (1+n*BFSWork.layerUnit n)*(u+1)+b+maskCost n (n+1+rankCost n u+b+6)+5
theorem wedgeQ_work (e:EdgeQ X) (c:ℕ) (xs:List X) (hl:xs.length=Fintype.card X) (U:Finset X)
    (z:X) (r:RankQ X) (i b:ℕ) (hr:∀x,(r x).2≤b) :
    (wedgeQ e c xs U z r i).2≤wedgeCost (Fintype.card X) b c := by
  let n:=Fintype.card X; let a:=inducedQ e U; let u:=c+2*n+4
  let t:=BFSWork.layer (edgeVal a) xs z n
  let p:=wedgePred (rankQ a u xs z) r (r z).1 i t.1
  have ht:t.2≤1+n*BFSWork.layerUnit n := by simpa only [t,hl,n] using BFSWork.layer_cost (edgeVal a) xs z n
  have hp (x:X) : (p x).2≤n+1+rankCost n u+b+6 := by
    have hs:=(BFSWork.seen_cost x t.1).trans (BFSWork.layer_size _ _ _ _); rw [hl] at hs
    have hd:=rankQ_work a u xs hl z x; have hx:=hr x
    change (BFSWork.seen x t.1).2+(rankQ a u xs z x).2+(r x).2+6≤_
    change (BFSWork.seen x t.1).2≤n+1 at hs
    change (rankQ a u xs z x).2≤rankCost n u at hd
    omega
  have hm:=maskQ_uniform xs hl p _ hp U
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (hr z)) hm) 5

def bfsQ (e:EdgeQ X) (xs:List X) (o:X) (r:RankQ X) : ℕ→Finset X→Result X×ℕ
  | 0,_ => (.leaf,1)
  | j+1,S =>
    let x:=farQ xs S o r
    if x.1=o then (.leaf,x.2+3) else
    let y:=parentQ e xs S x.1 r; let t:=bfsQ e xs o r j (S.erase x.1)
    (.join t.1 .leaf y.1 x.1,x.2+y.2+t.2+S.card+7)
omit [Fintype X] in
theorem bfsQ_val (e:EdgeQ X) (xs:List X) (hv:∀u,u∈xs) (o:X) (r:RankQ X) (j:ℕ) (S:Finset X) :
    (bfsQ e xs o r j S).1=bfs (edgeVal e) xs o (rVal r) j S := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    rw [bfsQ,bfs]
    by_cases h : deepest xs S o (rVal r)=o
    · have hq : (farQ xs S o r).1=o := (farQ_value xs hv S o r).trans h
      simp only [h,hq,ite_true]
    have hq : (farQ xs S o r).1≠o := fun hh=>h ((farQ_value xs hv S o r).symm.trans hh)
    rw [ite_eq_right hq,ite_eq_right h]; simp only [ih,farQ_value xs hv,parentQ_value]; rfl
def baseWork (n b c:ℕ) := 2*selectWork n b c+n+10
theorem bfsQ_work (e:EdgeQ X) (xs:List X) (hl:xs.length=Fintype.card X)
    (o:X) (r:RankQ X) (j:ℕ) (S:Finset X) (b c:ℕ) (hr:∀x,(r x).2≤b) (he:∀x y,(e x y).2≤c) :
    (bfsQ e xs o r j S).2≤(bfsQ e xs o r j S).1.steps*baseWork (Fintype.card X) b c := by
  let F:=baseWork (Fintype.card X) b c
  induction j generalizing S with
  | zero => change 1≤1*baseWork _ _ _; unfold baseWork; omega
  | succ j ih =>
    let x:=farQ xs S o r
    have hu:=farQ_work xs hl S o r b c hr
    change x.2≤selectWork (Fintype.card X) b c at hu
    by_cases h : x.1=o
    · simp only [bfsQ,show (farQ xs S o r).1=o from h,ite_true,Result.steps,Nat.one_mul]
      change x.2+3≤_; unfold baseWork; omega
    let y:=parentQ e xs S x.1 r; let t:=bfsQ e xs o r j (S.erase x.1)
    have hy:=parentQ_work e xs hl S x.1 r b c hr he
    change y.2≤selectWork (Fintype.card X) b c at hy
    have ht:=ih (S.erase x.1)
    change t.2≤t.1.steps*F at ht
    have hs:=S.card_le_univ
    simp only [bfsQ,show (farQ xs S o r).1≠o from h,ite_false,Result.steps]
    change x.2+y.2+t.2+S.card+7≤(t.1.steps+1+1)*F
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have w : 2*selectWork (Fintype.card X) b c+Fintype.card X+10=F := rfl
    omega

theorem rank_cap (g:Adj X) (o x:X) : rank g o x ≤ Fintype.card X := by
  let A:=(range (Fintype.card X+1)).filter (fun i=>x∈ball g o i)
  change least A≤_
  by_cases hn : A.Nonempty
  · rw [least,dite_eq_left hn]
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (min'_mem A hn)).1)
  rw [least,dite_eq_right hn]; exact Nat.zero_le _

variable (src dst:J→X)
def Supplies {I:Type} [Fintype I] (js:List J) (s t:I→X) : Prop :=
  ∀ U A d,(cheapScan src dst js U A d).1=cheap s t U A d
omit [Fintype X] in
theorem sparse_supplied {I:Type} [Fintype I] (js:List J) (s t:I→X) (h:Supplies src dst js s t)
    (U:Finset X) (k d:ℕ) (W:ℕ→Finset X×ℕ) :
    (sparseScan src dst js U k d W).1=sparse s t U k d (fun i=>(W i).1) := by
  simp only [sparseScan,hits_value,List.toFinset_range,sparse]
  apply congrArg least; apply Finset.filter_congr; intro i _; rw [h U (W i).1 d]
omit [Fintype X] in
theorem sparseScan_cap (js:List J) (U:Finset X) (k d:ℕ) (W:ℕ→Finset X×ℕ) :
    (sparseScan src dst js U k d W).1≤k*d := by
  let f:=fun i=>let m:=W i; let q:=cheapScan src dst js U m.1 d; (q.1,m.2+q.2+1)
  let A:=(hits f (List.range (k*d))).1
  change least A≤_
  by_cases hn:A.Nonempty
  · rw [least,dite_eq_left hn]
    have bound (u:ℕ) (hu:u∈A) : u<k*d := by
      change u∈(hits f (List.range (k*d))).1 at hu
      rw [hits_value,List.toFinset_range] at hu
      exact mem_range.mp (mem_filter.mp hu).1
    exact (bound _ (min'_mem A hn)).le
  rw [least,dite_eq_right hn]; exact Nat.zero_le _
omit [Fintype X] in
theorem sparseScan_twice (js:List J) (U:Finset X) (k R:ℕ) (W:ℕ→Finset X×ℕ) :
    2*(sparseScan src dst js U k (R/block k) W).1≤R := by
  have hk:2*k≤block k := by cases k <;> unfold block <;> nlinarith
  calc
    _ ≤ 2*(k*(R/block k)) := Nat.mul_le_mul_left 2 (sparseScan_cap src dst js U k _ W)
    _ = (2*k)*(R/block k) := (Nat.mul_assoc ..).symm
    _ ≤ block k*(R/block k) := Nat.mul_le_mul_right _ hk
    _ ≤ R := Nat.mul_div_le ..
def cutCost (n L j m:ℕ) := L*(m+j*(8*n+24)+4+L+3)+L+2
theorem cutCost_uniform (js:List J) (U:Finset X) (k d b L:ℕ) (W:ℕ→Finset X×ℕ)
    (work:∀i,(W i).2≤b) (hL:k*d≤L) :
    (sparseScan src dst js U k d W).2≤cutCost (Fintype.card X) L js.length b := by
  refine (sparseScan_work src dst js U k d b W (fun i _=>work i)).trans ?_
  unfold cutCost; gcongr

structure WedgeStep (X:Type) where
  z:X
  y:X
  i:ℕ
  B:Finset X
  rz:ℕ
def wedgeStep (e:EdgeQ X) (c:ℕ) (xs:List X) (js:List J) (k d t:ℕ) (U A:Finset X) (o:X) (r:RankQ X) :=
  let z:=tipQ e xs U o r t A; let y:=linkQ e xs A z.1; let W:=wedgeQ e c xs U z.1 r
  let i:=sparseScan src dst js U k d W; let B:=W i.1; let q:=r z.1
  (WedgeStep.mk z.1 y.1 i.1 B.1 q.1,z.2+y.2+i.2+B.2+q.2+8)
def wedgeData [Fintype J] (g:Adj X) (xs:List X) (k d t:ℕ) (U A:Finset X) (o:X) (r:X→ℕ) :=
  let z:=tip g xs U o r t A; let y:=link g xs A z; let W:=cone g U z r
  let i:=sparse src dst U k d W; WedgeStep.mk z y i (W i) (r z)
theorem wedgeStep_val {I:Type} [Fintype I] (s t':I→X) (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs)
    (js:List J) (hp:Supplies src dst js s t') (k d t:ℕ) (U A:Finset X) (o:X) (r:RankQ X) :
    (wedgeStep src dst e c xs js k d t U A o r).1=wedgeData s t' (edgeVal e) xs k d t U A o (rVal r) := by
  simp only [wedgeStep,wedgeData,tipQ_value e xs hv,linkQ_value,sparse_supplied src dst js s t' hp,wedgeQ_val e c xs hv]
  rfl
def wedgeStepCost (n L j b c:ℕ) := 2*selectWork n b c+cutCost n L j (wedgeCost n b c)+wedgeCost n b c+b+8
theorem wedgeStep_work (e:EdgeQ X) (c:ℕ) (xs:List X) (hl:xs.length=Fintype.card X)
    (js:List J) (k d t L:ℕ) (U A:Finset X) (o:X) (r:RankQ X) (b:ℕ)
    (hr:∀x,(r x).2≤b) (he:∀x y,(e x y).2≤c) (hL:k*d≤L) :
    (wedgeStep src dst e c xs js k d t U A o r).2≤wedgeStepCost (Fintype.card X) L js.length b c := by
  let z:=tipQ e xs U o r t A; let y:=linkQ e xs A z.1; let W:=wedgeQ e c xs U z.1 r
  let i:=sparseScan src dst js U k d W
  have hz:=tipQ_work e xs hl U o r t A b c hr he; have hy:=linkQ_work e xs hl A z.1 b c he
  have hw:=wedgeQ_work e c xs hl U z.1 r
  have hm:=hw i.1 b hr; have hi:=cutCost_uniform src dst js U k d (wedgeCost (Fintype.card X) b c) L W (fun j=>hw j b hr) hL
  have hq:=hr z.1
  change z.2≤_ at hz; change y.2≤_ at hy; change i.2≤_ at hi; change (W i.1).2≤_ at hm
  change z.2+y.2+i.2+(W i.1).2+(r z.1).2+8≤_; unfold wedgeStepCost; omega
structure CenterStep (X:Type) where
  t:ℕ
  d:ℕ
  A:Finset X
  U:Finset X
def diffCost (U A:Finset X) := (U.card+A.card+3)^2+4
def diffLimit (n:ℕ) := (n+n+3)^2+4
omit [DecidableEq X] in
theorem diffCost_bound (U A:Finset X) : diffCost U A≤diffLimit (Fintype.card X) := by
  unfold diffCost diffLimit; gcongr <;> exact card_le_univ _
def centerStep (xs:List X) (js:List J) (k R:ℕ) (S:Finset X) (r:RankQ X) :=
  let d:=R/block k; let i:=sparseScan src dst js S k d fun i=>let q:=centerQ xs S r (R/2+2*i); (q.1,q.2+4)
  let t:=R/2+2*i.1; let A:=centerQ xs S r t
  (CenterStep.mk t d A.1 (S \ A.1),i.2+A.2+diffCost S A.1+S.card+12)
def centerData [Fintype J] (k R:ℕ) (S:Finset X) (r:X→ℕ) :=
  let d:=R/block k; let i:=sparse src dst S k d fun i=>central S r (R/2+2*i)
  let t:=R/2+2*i; let A:=central S r t
  CenterStep.mk t d A (S \ A)
omit [Fintype X] in
theorem centerStep_val {I:Type} [Fintype I] (s t':I→X) (xs:List X) (hv:∀u,u∈xs) (js:List J)
    (hp:Supplies src dst js s t') (k R:ℕ) (S:Finset X) (r:RankQ X) :
    (centerStep src dst xs js k R S r).1=centerData s t' k R S (rVal r) := by
  simp only [centerStep,centerData,sparse_supplied src dst js s t' hp,centerQ_val xs hv]
def centerStepCost (n L j b:ℕ) := cutCost n L j (maskCost n (b+1)+4)+maskCost n (b+1)+diffLimit n+n+12
theorem centerStep_work (xs:List X) (hl:xs.length=Fintype.card X) (js:List J)
    (k R L:ℕ) (S:Finset X) (r:RankQ X) (b:ℕ) (hr:∀x,(r x).2≤b) (hL:k*(R/block k)≤L) :
    (centerStep src dst xs js k R S r).2≤centerStepCost (Fintype.card X) L js.length b := by
  let n:=Fintype.card X; let W:=fun i=>let q:=centerQ xs S r (R/2+2*i); (q.1,q.2+4)
  let i:=sparseScan src dst js S k (R/block k) W; let A:=centerQ xs S r (R/2+2*i.1)
  have hc:=centerQ_work xs hl S r
  have hi:=cutCost_uniform src dst js S k (R/block k) (maskCost n (b+1)+4) L W (fun j=>Nat.add_le_add_right (hc _ b hr) 4) hL
  have ha:=hc (R/2+2*i.1) b hr; have hd:=diffCost_bound S A.1; have hs:=S.card_le_univ
  change i.2≤cutCost n L js.length (maskCost n (b+1)+4) at hi
  change A.2≤maskCost n (b+1) at ha; change diffCost S A.1≤diffLimit n at hd; change S.card≤n at hs
  change i.2+A.2+diffCost S A.1+S.card+12≤centerStepCost n L js.length b
  unfold centerStepCost; omega

abbrev SubQ (X:Type) := Finset X→X→ℕ→RankQ X→Result X×ℕ
def sweepQ (e:EdgeQ X) (c:ℕ) (xs:List X) (js:List J) (k:ℕ) (sub:SubQ X)
    (A:Finset X) (o:X) (r:RankQ X) (R t d:ℕ) : ℕ→Finset X→Result X×ℕ
  | 0,_ => let v:=sub A o t r; (v.1,v.2+1)
  | j+1,U =>
    if U.Nonempty then
      let p:=wedgeStep src dst e c xs js k d t U A o r
      let a:=sweepQ e c xs js k sub A o r R t d j (U \ p.1.B)
      let b:=sub p.1.B p.1.z (R+2*p.1.i-p.1.rz) (rankQ (inducedQ e U) (c+2*Fintype.card X+4) xs p.1.z)
      (.join a.1 b.1 p.1.y p.1.z,p.2+a.2+b.2+diffCost U p.1.B+U.card+10)
    else let v:=sub A o t r; (v.1,v.2+U.card+2)
def planQ (e:EdgeQ X) (c:ℕ) (xs:List X) (js:List J) (k:ℕ) : ℕ→SubQ X
  | 0 => fun S o _ r=>let v:=bfsQ e xs o r S.card S; (v.1,v.2+S.card+2)
  | h+1 => fun S o R r=>
    if R<block k then let v:=bfsQ e xs o r S.card S; (v.1,v.2+S.card+5) else
    let p:=centerStep src dst xs js k R S r
    let v:=sweepQ src dst e c xs js k (planQ e c xs js k h) p.1.A o r R p.1.t p.1.d p.1.U.card p.1.U
    (.mark v.1,p.2+v.2+p.1.U.card+7)
theorem sweepQ_val {I:Type} [Fintype I] (s t':I→X) (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (js:List J)
    (hp:Supplies src dst js s t') (k:ℕ) (sub:SubQ X) (f:Solver X)
    (hs:∀A o t r,(sub A o t r).1=f A o t (rVal r)) (A:Finset X) (o:X) (r:RankQ X)
    (R t d j:ℕ) (U:Finset X) :
    (sweepQ src dst e c xs js k sub A o r R t d j U).1=sweep (edgeVal e) xs s t' k f A o (rVal r) R t d j U := by
  induction j generalizing U with
  | zero => exact hs A o t r
  | succ j ih =>
    rw [sweepQ,sweep]
    by_cases hn:U.Nonempty
    · simp only [hn,ite_true,ih,hs,wedgeStep_val src dst s t' e c xs hv js hp,
        wedgeData,rankQ_val _ _ xs hv,inducedQ_val]
    simp only [hn,ite_false,hs]
theorem planQ_val {I:Type} [Fintype I] (s t':I→X) (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (js:List J)
    (hp:Supplies src dst js s t') (k h:ℕ) (S:Finset X) (o:X) (R:ℕ) (r:RankQ X) :
    (planQ src dst e c xs js k h S o R r).1=plan (edgeVal e) xs s t' k h S o R (rVal r) := by
  induction h generalizing S o R r with
  | zero => exact bfsQ_val e xs hv o r S.card S
  | succ h ih =>
    rw [planQ,plan]; by_cases hR:R<block k
    · simp only [hR,ite_true,bfsQ_val e xs hv]
    simp only [hR,ite_false,sweepQ_val src dst s t' e c xs hv js hp k _ _ ih,centerStep_val src dst s t' xs hv js hp,centerData]
def rankLimit (n c:ℕ) := rankCost n (c+2*n+4)
def nodeWork (n k M j c:ℕ) :=
  let b:=rankLimit n c; let L:=k*M
  baseWork n b c+wedgeStepCost n L j b c+centerStepCost n L j b+diffLimit n+6*n+50
theorem steps_pos {Y:Type} (a:Result Y) : 0<a.steps := by cases a <;> simp [Result.steps]
theorem sweepQ_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X)
    (hl:xs.length=Fintype.card X) (js:List J)
    (k M:ℕ) (sub:SubQ X) (A:Finset X) (o:X) (r:RankQ X) (R t d j:ℕ) (U:Finset X)
    (hR:R≤M) (ht:t≤2*R) (hd:d=R/block k) (hr:∀x,(r x).2≤rankLimit (Fintype.card X) c)
    (hs : ∀B z T (q:RankQ X), T≤2*R → (∀x,(q x).2≤rankLimit (Fintype.card X) c) →
      (sub B z T q).2≤(sub B z T q).1.steps*nodeWork (Fintype.card X) k M js.length c) :
    let a:=sweepQ src dst e c xs js k sub A o r R t d j U
    a.2≤a.1.steps*nodeWork (Fintype.card X) k M js.length c+(Fintype.card X+3) := by
  let n:=Fintype.card X; let b:=rankLimit n c; let F:=nodeWork n k M js.length c
  have hbase:=hs A o t r ht hr
  induction j generalizing U with
  | zero =>
    change (sub A o t r).2+1≤(sub A o t r).1.steps*nodeWork _ _ _ _ _+(_+3)
    omega
  | succ j ih =>
    rw [sweepQ]; by_cases hn:U.Nonempty
    · simp only [hn,ite_true]
      let p:=wedgeStep src dst e c xs js k d t U A o r
      let q:=rankQ (inducedQ e U) (c+2*n+4) xs p.1.z
      let tail:=sweepQ src dst e c xs js k sub A o r R t d j (U \ p.1.B)
      let child:=sub p.1.B p.1.z (R+2*p.1.i-p.1.rz) q
      have hi:2*p.1.i≤R := by subst d; exact sparseScan_twice src dst js U k R _
      have hq (x:X) : (q x).2≤rankLimit n c := rankQ_work _ _ xs hl _ _
      have hc:=hs p.1.B p.1.z _ q (show R+2*p.1.i-p.1.rz≤2*R by omega) hq
      have ha:=ih (U \ p.1.B)
      change tail.2≤tail.1.steps*F+(n+3) at ha; change child.2≤child.1.steps*F at hc
      have hL:k*d≤k*M := Nat.mul_le_mul_left _ (hd ▸ (Nat.div_le_self R _).trans hR)
      have hw:=wedgeStep_work src dst e c xs hl js k d t (k*M) U A o r b hr he hL
      have hdiff:=diffCost_bound U p.1.B; have hU:=U.card_le_univ
      change p.2≤wedgeStepCost n (k*M) js.length b c at hw
      change diffCost U p.1.B≤diffLimit n at hdiff; change U.card≤n at hU
      have hpay : p.2+diffCost U p.1.B+U.card+10≤F := by dsimp [F,nodeWork,b] at *; omega
      change p.2+tail.2+child.2+diffCost U p.1.B+U.card+10≤(tail.1.steps+child.1.steps+1)*F+(n+3)
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
    simp only [hn,ite_false]
    have hU:=U.card_le_univ
    change (sub A o t r).2+U.card+2≤(sub A o t r).1.steps*nodeWork _ _ _ _ _+(_+3)
    omega
theorem base_absorbed (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X)
    (hl:xs.length=Fintype.card X) (S:Finset X) (o:X) (r:RankQ X) (k M j:ℕ)
    (hr:∀x,(r x).2≤rankLimit (Fintype.card X) c) :
    let a:=bfsQ e xs o r S.card S
    a.2+S.card+5≤a.1.steps*nodeWork (Fintype.card X) k M j c := by
  let a:=bfsQ e xs o r S.card S; let n:=Fintype.card X; let b:=rankLimit n c
  have h:=bfsQ_work e xs hl o r S.card S b c hr he; change a.2≤a.1.steps*baseWork n b c at h
  have hn:=S.card_le_univ; have hp:=steps_pos a.1
  have hm:n+5≤a.1.steps*(n+5) := Nat.le_mul_of_pos_left _ hp
  have hf:baseWork n b c+(n+5)≤nodeWork n k M j c := by dsimp [nodeWork,b]; omega
  change a.2+S.card+5≤a.1.steps*nodeWork n k M j c; change S.card≤n at hn
  calc
    _ ≤ a.1.steps*baseWork n b c+a.1.steps*(n+5) := by omega
    _ ≤ _ := by rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ hf
theorem planQ_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X)
    (hl:xs.length=Fintype.card X) (js:List J) (k M h:ℕ) (S:Finset X) (o:X) (R:ℕ) (r:RankQ X)
    (hM:R*2^h≤M) (hr:∀x,(r x).2≤rankLimit (Fintype.card X) c) :
    let a:=planQ src dst e c xs js k h S o R r
    a.2≤a.1.steps*nodeWork (Fintype.card X) k M js.length c := by
  let n:=Fintype.card X; let b:=rankLimit n c; let F:=nodeWork n k M js.length c
  induction h generalizing S o R r with
  | zero =>
    have h:=base_absorbed e c he xs hl S o r k M js.length hr
    change (bfsQ e xs o r S.card S).2+S.card+2≤(bfsQ e xs o r S.card S).1.steps*nodeWork _ _ _ _ _
    exact (by omega : (bfsQ e xs o r S.card S).2+S.card+2≤(bfsQ e xs o r S.card S).2+S.card+5).trans h
  | succ h ih =>
    rw [planQ]; by_cases hh:R<block k
    · simp only [hh,ite_true]; exact base_absorbed e c he xs hl S o r k M js.length hr
    simp only [hh,ite_false]
    let p:=centerStep src dst xs js k R S r; let sub:=planQ src dst e c xs js k h
    let v:=sweepQ src dst e c xs js k sub p.1.A o r R p.1.t p.1.d p.1.U.card p.1.U
    have hR : R≤M := (Nat.le_mul_of_pos_right R (pow_pos (by decide : 0<2) _)).trans hM
    have hsub (B z T q) (hT:T≤2*R) (hq:∀x,(q x).2≤b) :
        (sub B z T q).2≤(sub B z T q).1.steps*F := by
      apply ih B z T q _ hq
      calc
        _ ≤ (2*R)*2^h := Nat.mul_le_mul_right _ hT
        _ = R*2^(h+1) := by rw [pow_succ]; ring
        _ ≤ _ := hM
    have hd:p.1.d=R/block k := rfl
    have ht:p.1.t≤2*R := by
      let W:=fun i=>let q:=centerQ xs S r (R/2+2*i); (q.1,q.2+4)
      change R/2+2*(sparseScan src dst js S k (R/block k) W).1≤_
      have hi:=sparseScan_twice src dst js S k R W; omega
    have hvv:=sweepQ_work src dst e c he xs hl js k M sub p.1.A o r R p.1.t p.1.d p.1.U.card p.1.U hR ht hd hr hsub
    change v.2≤v.1.steps*F+(n+3) at hvv
    have hL:k*(R/block k)≤k*M := Nat.mul_le_mul_left _ ((Nat.div_le_self R _).trans hR)
    have hc:=centerStep_work src dst xs hl js k R (k*M) S r b hr hL
    change p.2≤centerStepCost n (k*M) js.length b at hc
    have hU:=p.1.U.card_le_univ; change p.1.U.card≤n at hU
    have hpay:p.2+p.1.U.card+7+(n+3)≤F := by dsimp [F,nodeWork,b] at *; omega
    change p.2+v.2+p.1.U.card+7≤(v.1.steps+1)*F
    rw [Nat.add_mul,Nat.one_mul]; omega

#print axioms bfsQ_val
#print axioms rank_cap
#print axioms wedgeQ_val
#print axioms wedgeStep_work
#print axioms centerStep_work
#print axioms sweepQ_val
#print axioms planQ_val
#print axioms sweepQ_work
#print axioms planQ_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
