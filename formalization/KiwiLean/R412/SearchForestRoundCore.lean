import KiwiLean.R412.SearchForestPlanCore
import KiwiLean.R412.ConeList

/-! Materialized directed arcs, integer demand bank, and every physical round
of the forest machine, including the cost of the extracted tree metric. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone Stretch.Cone.Run Stretch
variable {X J:Type} [DecidableEq X] [Fintype X]

theorem depth_power (n:ℕ) (hn:2≤n) : 2^depth n≤(4*n)^6 := by
  have h : 0<Nat.clog 2 (2*n) := Nat.clog_pos (by decide) (by omega)
  have hc:=Nat.pow_pred_clog_lt_self (b:=2) (x:=2*n) (by decide) (by omega)
  change 2^(Nat.clog 2 (2*n)-1)<2*n at hc
  have hj:Nat.clog 2 (2*n)=Nat.clog 2 (2*n)-1+1 := by omega
  have hp:2^Nat.clog 2 (2*n)≤4*n := by
    conv_lhs => rw [hj,pow_succ]
    omega
  unfold depth; rw [Nat.mul_comm 6,pow_mul]; exact Nat.pow_le_pow_left hp 6

/-- Form the ordered Cartesian product row by row. Both building and
appending a row visit each of its cells. -/
def pairRows (xs:List X) : List X→List (X×X)×ℕ
  | [] => ([],1)
  | a::as => let t:=pairRows xs as; ((xs.map (a,·))++t.1,2*xs.length+4+t.2)
omit [DecidableEq X] [Fintype X] in
theorem pairRows_val (xs ys:List X) : (pairRows xs ys).1=ys ×ˢ xs := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [pairRows,List.product_cons,ih]
omit [DecidableEq X] [Fintype X] in
theorem pairRows_work (xs ys:List X) : (pairRows xs ys).2=ys.length*(2*xs.length+4)+1 := by
  induction ys with
  | nil => simp [pairRows]
  | cons y ys ih => simp only [pairRows,ih,List.length_cons,Nat.succ_mul]; omega
def arcReads (e:EdgeQ X) : List (X×X)→(List (Arc (edgeVal e)))×ℕ
  | [] => ([],1)
  | p::ps =>
    let q:=e p.1 p.2; let t:=arcReads e ps
    if h:q.1=true then (⟨p,mem_filter.mpr ⟨mem_univ _,h⟩⟩::t.1,q.2+4+t.2)
    else (t.1,q.2+4+t.2)
omit [DecidableEq X] in
theorem arcReads_val (e:EdgeQ X) (ps:List (X×X)) :
    ((arcReads e ps).1.map Subtype.val)=ps.filter (fun p=>(e p.1 p.2).1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h:(e p.1 p.2).1 <;> simp [arcReads,h,ih]
omit [DecidableEq X] in
theorem arcReads_work (e:EdgeQ X) (c:ℕ) (he:∀a b,(e a b).2≤c) (ps:List (X×X)) :
    (arcReads e ps).2≤ps.length*(c+4)+1 := by
  induction ps with
  | nil => simp [arcReads]
  | cons p ps ih =>
    have hp:=he p.1 p.2
    cases h:(e p.1 p.2).1 <;> simp only [arcReads,h,Bool.false_eq_true,dite_true,dite_false,List.length_cons,Nat.succ_mul] <;> omega
def arcMeter (e:EdgeQ X) (xs:List X) :=
  let p:=pairRows xs xs; let a:=arcReads e p.1
  (a.1,p.2+a.2+2)
omit [DecidableEq X] in
theorem arcs_val (e:EdgeQ X) (xs:List X) :
    (arcMeter e xs).1.map Subtype.val=(xs ×ˢ xs).filter (fun p=>(e p.1 p.2).1) := by
  simp only [arcMeter,arcReads_val,pairRows_val]
omit [DecidableEq X] in
theorem arcs_nodup (e:EdgeQ X) (xs:List X) (hx:xs.Nodup) : (arcMeter e xs).1.Nodup := by
  apply List.Nodup.of_map Subtype.val; rw [arcs_val]; exact (hx.product hx).filter _
omit [DecidableEq X] in
theorem arcs_full (e:EdgeQ X) (xs:List X) (hv:∀u,u∈xs) (a:Arc (edgeVal e)) : a∈(arcMeter e xs).1 := by
  have ha:a.val∈(arcMeter e xs).1.map Subtype.val := by
    rw [arcs_val]; exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hv _,hv _⟩,(mem_filter.mp a.property).2⟩
  obtain ⟨z,hz,he⟩:=List.mem_map.mp ha; exact (Subtype.ext he : z=a) ▸ hz
omit [DecidableEq X] in
theorem arcs_order (e:EdgeQ X) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) :
    (arcMeter e xs).1.Perm (univ:Finset (Arc (edgeVal e))).toList :=
  (List.perm_ext_iff_of_nodup (arcs_nodup e xs hx) (nodup_toList _)).mpr (by simp [arcs_full e xs hv])
def arcEntryCost (n c:ℕ) := (n+1)^2*(c+10)+n+3
omit [DecidableEq X] in
theorem arcs_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X) (hl:xs.length=Fintype.card X) :
    (arcMeter e xs).2≤arcEntryCost (Fintype.card X) c := by
  have hp:=pairRows_work xs xs
  have hr:=arcReads_work e c he (pairRows xs xs).1
  have hh:(pairRows xs xs).1.length=(Fintype.card X)*(Fintype.card X) := by rw [pairRows_val,List.length_product,hl]
  rw [hh] at hr; rw [hl] at hp
  let n:=Fintype.card X
  change (pairRows xs xs).2=n*(2*n+4)+1 at hp
  change (arcReads e (pairRows xs xs).1).2≤n*n*(c+4)+1 at hr
  change (pairRows xs xs).2+(arcReads e (pairRows xs xs).1).2+2≤arcEntryCost n c
  unfold arcEntryCost
  nlinarith [Nat.zero_le (n^2*c),Nat.zero_le (n*c),Nat.zero_le (n^2)]
def bankTotal (ps:List (J×ℕ)) : ℕ×ℕ := ((ps.map Prod.snd).sum,4*ps.length+1)
def copyRows (m T:ℕ) : List (J×ℕ)→List J×ℕ
  | [] => ([],1)
  | p::ps =>
    let a:=m*p.2/T+1; let tail:=copyRows m T ps
    ((List.replicate a p.1)++tail.1,2*a+7+tail.2)
theorem copyRows_sum (m T:ℕ) (ps:List (J×ℕ)) (f:J→ℕ) :
    ((copyRows m T ps).1.map f).sum=(ps.map (fun p=>(m*p.2/T+1)*f p.1)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [copyRows,List.map_append,List.map_replicate,List.sum_append,
                              List.sum_const_nat,List.map_cons,List.sum_cons,ih]
theorem copyRows_len (m T:ℕ) (ps:List (J×ℕ)) :
    (copyRows m T ps).1.length=(ps.map (fun p=>m*p.2/T+1)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [copyRows,List.length_append,List.length_replicate,List.map_cons,List.sum_cons,ih]
theorem copyRows_work (m T:ℕ) (ps:List (J×ℕ)) :
    (copyRows m T ps).2=2*(copyRows m T ps).1.length+7*ps.length+1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [copyRows,List.length_append,List.length_replicate,List.length_cons,ih]; omega
def demandsQ (ps:List (J×ℕ)) :=
  let T:=bankTotal ps; let L:=copyRows ps.length T.1 ps
  (L.1,T.2+L.2+ps.length+3)
theorem demandsQ_work (ps:List (J×ℕ)) :
    (demandsQ ps).2=2*(demandsQ ps).1.length+12*ps.length+5 := by
  change (4*ps.length+1)+(copyRows ps.length (bankTotal ps).1 ps).2+ps.length+3=_
  rw [copyRows_work]; change _=2*(copyRows ps.length (bankTotal ps).1 ps).1.length+12*ps.length+5; omega
def bank (js:List J) (w:J→ℕ) : List (J×ℕ) := js.map fun j=>(j,w j)
section
variable [Fintype J]
theorem list_sum_all (js:List J) (hp:js.Perm (univ:Finset J).toList) (f:J→ℕ) :
    (js.map f).sum=∑j,f j := (hp.map f).sum_eq.trans (sum_map_toList _ f)
theorem total_bank (js:List J) (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) :
    (bankTotal (bank js w)).1=∑j,w j := by
  change ((js.map (fun j=>(j,w j))).map Prod.snd).sum=_
  rw [List.map_map]; exact list_sum_all js hp w
theorem length_bank (js:List J) (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) :
    (bank js w).length=Fintype.card J := by simpa [bank] using hp.length_eq
theorem demandsQ_sum (js:List J) (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) (f:J→ℕ) :
    ((demandsQ (bank js w)).1.map f).sum=∑v:Demands w,f v.1 := by
  change ((copyRows _ _ _).1.map f).sum=_
  rw [copyRows_sum,total_bank js hp,length_bank js hp,bank,List.map_map]
  calc
    _ = ∑j, amount w j*f j := list_sum_all js hp (fun j=>amount w j*f j)
    _ = _ := by rw [Fintype.sum_sigma]; simp
theorem demandsQ_len (js:List J) (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) :
    (demandsQ (bank js w)).1.length=Fintype.card (Demands w) := by
  change (copyRows _ _ _).1.length=_
  rw [copyRows_len,total_bank js hp,length_bank js hp,bank,List.map_map,Fintype.card_sigma]
  calc
    _ = ∑j, amount w j := list_sum_all js hp (amount w)
    _ = ∑j, Fintype.card (Fin (amount w j)) := Finset.sum_congr rfl (fun j _=>(Fintype.card_fin _).symm)
omit [Fintype X] in
theorem demands_supply (src dst:J→X) (js:List J) (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) :
    Supplies src dst (demandsQ (bank js w)).1 (fun z:Demands w=>src z.1) (fun z=>dst z.1) := by
  intro U A d
  rw [cheapScan,edgeScan_value,demandsQ_sum js hp w (boundaryBit src dst U A),demandsQ_sum js hp w (volumeBit src dst A)]
  rfl
end

def pow2Q : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | j+1 => let t:=pow2Q j; (t.1*2,t.2+2)
theorem pow2Q_value (i:ℕ) : (pow2Q i).1=2^i := by induction i <;> simp_all [pow2Q,pow_succ]
theorem pow2Q_work (i:ℕ) : (pow2Q i).2=2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => change (pow2Q i).2+2=2*(i+1)+1; omega
def depthQ (n:ℕ) :=
  let p:=fun i=>let q:=pow2Q i; (decide (2*n≤q.1),q.2+2)
  let t:=hits p (List.range (2*n+1))
  (6*least t.1,t.2+t.1.card+6)
theorem depthQ_value (n:ℕ) : (depthQ n).1=depth n := by
  let m:=Nat.clog 2 (2*n); let A:=(range (2*n+1)).filter (fun i=>2*n≤2^i)
  have cap:m≤2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hm:m∈A := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.le_pow_clog (by decide) _⟩
  have hmin:least A=m := by
    rw [least,dite_eq_left ⟨m,hm⟩]
    apply Nat.le_antisymm (min'_le _ _ hm)
    have hminmem:=min'_mem A (show A.Nonempty from ⟨m,hm⟩)
    exact Nat.clog_le_of_le_pow ((Finset.mem_filter.mp (show _∈(range (2*n+1)).filter (fun i=>2*n≤2^i) from hminmem)).2)
  simp only [depthQ,hits_value,List.toFinset_range,pow2Q_value,decide_eq_true_eq]
  exact congrArg (6*·) hmin
def depthCost (n:ℕ) := (2*n+1)*((4*n+3)+(2*n+1)+3)+(2*n+1)+6
theorem depthQ_work (n:ℕ) : (depthQ n).2≤depthCost n := by
  let p:=fun i=>let q:=pow2Q i; (decide (2*n≤q.1),q.2+2)
  let v:=List.range (2*n+1)
  have hc:=hits_count p v
  have hh:=hits_work p v (4*n+3) (fun i hi=>by
    have h: i<2*n+1:=List.mem_range.mp hi
    change (pow2Q i).2+2≤_; rw [pow2Q_work]; omega)
  simp only [v,List.length_range] at hc hh
  exact Nat.add_le_add_right (Nat.add_le_add hh hc) 6
def pickerQ (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (ps:List (J×ℕ)) :=
  let a:=demandsQ ps; let n:=Fintype.card X; let k:=depthQ n
  let u:=planQ src dst e c xs a.1 k.1 k.1 univ o n (rankQ e c xs o)
  (u.1,a.2+k.2+u.2+n+7)
theorem pickerQ_val [Fintype J] (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (src dst:J→X)
    (o:X) (js:List J) (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) :
    (pickerQ e c xs src dst o (bank js w)).1=picker (edgeVal e) xs src dst o w := by
  dsimp only [pickerQ,picker]
  rw [depthQ_value,planQ_val src dst _ _ e c xs hv _ (demands_supply src dst js hp w),rankQ_val e c xs hv]
def radiusMax (n:ℕ) := n*(4*n)^6
def treeCap (n:ℕ) := (2*(6*Perturbation.levels n)+2)*n
def pickerCost (n c t:ℕ) :=
  (2*(2*n^2)+12*n^2+5)+depthCost n+t*nodeWork n (depth n) (radiusMax n) (2*n^2) c+n+7
theorem node_mono (n k M j l c:ℕ) (h:j≤l) : nodeWork n k M j c≤nodeWork n k M l c := by
  dsimp only [nodeWork,wedgeStepCost,centerStepCost,cutCost]; gcongr
theorem pickerQ_work [Fintype J] [Nonempty J] (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c)
    (xs:List X) (hl:xs.length=Fintype.card X) (src dst:J→X) (o:X) (js:List J)
    (hp:js.Perm (univ:Finset J).toList) (w:J→ℕ) (hw:∀j,0<w j) (hn:2≤Fintype.card X)
    (hj:Fintype.card J≤Fintype.card X^2) :
    let a:=pickerQ e c xs src dst o (bank js w)
    a.2≤pickerCost (Fintype.card X) c a.1.steps := by
  let n:=Fintype.card X; let k:=depth n; let ps:=bank js w
  let v:=demandsQ ps; let r:=rankQ e c xs o; let a:=planQ src dst e c xs v.1 k k univ o n r
  have hM:n*2^k≤radiusMax n := Nat.mul_le_mul_left n (depth_power n hn)
  have hr (x:X) : (r x).2≤rankLimit n c := by
    refine (rankQ_work e c xs hl o x).trans ?_; unfold rankLimit rankCost; gcongr; omega
  have hpw:=planQ_work src dst e c he xs hl v.1 k (radiusMax n) k univ o n r hM hr
  change a.2≤a.1.steps*nodeWork n k (radiusMax n) v.1.length c at hpw
  have hm:v.1.length≤2*n^2 := by
    rw [show v.1.length=Fintype.card (Demands w) from demandsQ_len js hp w]
    exact (fresh_bound hw).trans (Nat.mul_le_mul_left 2 hj)
  have hlen:ps.length≤n^2 := (length_bank js hp w).le.trans hj; have hvc:=demandsQ_work ps
  change v.2=2*v.1.length+12*ps.length+5 at hvc
  have ha:=hpw.trans (Nat.mul_le_mul_left _ (node_mono n k (radiusMax n) _ _ c hm))
  have hk:=depthQ_work n
  simp only [pickerQ,depthQ_value]
  change v.2+(depthQ n).2+a.2+n+7≤pickerCost n c a.1.steps
  change a.2≤a.1.steps*nodeWork n (depth n) (radiusMax n) (2*n^2) c at ha
  unfold pickerCost; omega
structure RoundRecord (X J:Type) where
  out:List (Result X)
  prices:List (J×ℕ)
  visits:ℕ
def runRounds (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (js:List J) : ℕ→RoundRecord X J
  | 0 => ⟨[],js.map (fun j=>(j,1)),4*js.length+1⟩
  | h+1 =>
    let L:=runRounds e c xs src dst o js h
    let a:=pickerQ e c xs src dst o L.prices; let p:=reprice a.1 xs src dst L.prices
    ⟨L.out++[a.1],p.1,L.visits+a.2+p.2+L.out.length+9⟩
theorem reprice_bank (a:Result X) (xs:List X) (hv:∀u,u∈xs) (src dst:J→X) (js:List J) (w:J→ℕ) :
    (reprice a xs src dst (bank js w)).1=bank js (fun j=>w j*(Fintype.card X+rank a.test (dst j) (src j))) := by
  rw [reprice_value a xs hv]
  simp only [bank,List.map_map,Function.comp_def]
theorem runRounds_val [Fintype J] [DecidableEq J] (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs)
    (src dst:J→X) (o:X) (js:List J) (hp:js.Perm (univ:Finset J).toList) (t:ℕ) :
    let a:=runRounds e c xs src dst o js t; let L:=rounds (edgeVal e) xs src dst o t
    a.out=L.out ∧ a.prices=bank js (read L.entries) := by
  induction t with
  | zero =>
    change _= ([]:List (Result X)) ∧ _=bank js (read (store (fun _:J=>1)))
    rw [read_store]; exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨ho,hw⟩:=ih
    simp only [runRounds,rounds,ho,hw,pickerQ_val e c xs hv src dst o js hp,read_store,reprice_bank _ xs hv,and_self]
def sourceEdge (g:Adj X) (x y:X) := (g x y,1)
omit [DecidableEq X] [Fintype X] in
theorem source_val (g:Adj X) : edgeVal (sourceEdge g)=g := rfl
def rowEdge (rows:List ((X×X)×Bool)) (x y:X) : Bool×ℕ :=
  match rows with
  | [] => (false,1)
  | a::as => if a.1=(x,y) then (a.2,4) else
             let q:=rowEdge as x y; (q.1,q.2+4)
omit [Fintype X] in
theorem rowEdge_charge (rows:List ((X×X)×Bool)) (x y:X) :
    (rowEdge rows x y).2≤4*rows.length+1 := by
  induction rows with
  | nil => simp [rowEdge]
  | cons a as ih => by_cases h:a.1=(x,y) <;> simp [rowEdge,h] <;> omega
def graphForest (e:EdgeQ X) (c:ℕ) (xs:List X) (o:X) :=
  let n:=Fintype.card X; let js:=arcMeter e xs
  let L:=runRounds e c xs (fun j:Arc (edgeVal e)=>j.val.1) (fun j=>j.val.2) o js.1 (n^2)
  (L.out,js.2+L.visits+5)
def meteredForest (g:Adj X) (xs:List X) (o:X) := graphForest (sourceEdge g) 1 xs o
theorem graphForest_val (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) (o:X) :
    (graphForest e c xs o).1=forest (edgeVal e) xs o :=
  (runRounds_val e c xs hv _ _ o _ (arcs_order _ xs hv hx) _).1
theorem meteredForest_val (g:Adj X) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) (o:X) :
    (meteredForest g xs o).1=forest g xs o := graphForest_val _ _ xs hv hx o
def roundCost (n c:ℕ) := pickerCost n c (treeCap n)+n^2*(distanceCharge n (treeCap n)+6)+n^2+9
def forestCost (n c:ℕ) := arcEntryCost n c+(4*n^2+1+n^2*roundCost n c)+5
theorem pickerCost_mono (n c u v:ℕ) (h:u≤v) : pickerCost n c u≤pickerCost n c v := by
  unfold pickerCost; gcongr
theorem runRounds_work [Fintype J] [DecidableEq J] [Nonempty J] (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c)
    (xs:List X) (hv:∀u,u∈xs) (hl:xs.length=Fintype.card X) (o:X) {G:SimpleGraph X}
    (E:Edges G J) (H:Represents (edgeVal e) G) (hg:G.Connected) (hn:2≤Fintype.card X)
    (js:List J) (hp:js.Perm (univ:Finset J).toList) (hj:Fintype.card J≤Fintype.card X^2)
    (t:ℕ) (ht:t≤Fintype.card X^2) :
    (runRounds e c xs E.src E.dst o js t).visits≤4*Fintype.card X^2+1+t*roundCost (Fintype.card X) c := by
  let n:=Fintype.card X
  have hjv:js.length≤n^2 := by
    have hh:=hp.length_eq; simp only [length_toList,card_univ] at hh
    exact hh.le.trans hj
  induction t with
  | zero => change 4*js.length+1≤4*n^2+1+0*roundCost n c; omega
  | succ t ih =>
    let L:=rounds (edgeVal e) xs E.src E.dst o t; let a:=runRounds e c xs E.src E.dst o js t
    let w:=read L.entries; let p:=pickerQ e c xs E.src E.dst o a.prices
    have vv:=runRounds_val e c xs hv E.src E.dst o js hp t
    have hw:a.prices=bank js w:=vv.2; have ho:a.out=L.out:=vv.1
    have spec:=rounds_spec (edgeVal e) xs o E t
    have wreal:w=demand (edgeVal e) xs o E t := by
      change read (rounds _ _ _ _ _ _).entries=_; rw [spec.1,read_store]
    have wpos:∀j,0<w j := by rw [wreal]; exact weight_pos _ (by omega) _
    have pv:p.1=picker (edgeVal e) xs E.src E.dst o w := by
      dsimp only [p]; rw [hw,pickerQ_val e c xs hv E.src E.dst o js hp w]
    have cap:p.1.steps≤treeCap n := by rw [pv]; exact (oracle_tree o E H hv hg hn hj wpos).2.2.1
    have hm:=pickerQ_work e c he xs hl E.src E.dst o js hp w wpos hn hj
    rw [←hw] at hm; change p.2≤pickerCost n c p.1.steps at hm
    have hm':=hm.trans (pickerCost_mono n c _ _ cap)
    have rwk:=reprice_work p.1 xs hl E.src E.dst a.prices
    have hlen:a.prices.length≤n^2 := hw ▸ (length_bank js hp w).le.trans hj
    have hdist:distanceCharge n p.1.steps≤distanceCharge n (treeCap n) := by unfold distanceCharge; gcongr
    have hr:=rwk.trans (Nat.mul_le_mul hlen (Nat.add_le_add_right hdist 6))
    have hT:a.out.length=t := by
      rw [ho]; change (rounds (edgeVal e) xs E.src E.dst o t).out.length=t
      rw [spec.2,List.length_map,List.length_range]
    have htn:t≤n^2 := (Nat.le_succ t).trans ht; have hprior:=ih htn
    change a.visits≤4*n^2+1+t*roundCost n c at hprior
    change a.visits+p.2+(reprice p.1 xs E.src E.dst a.prices).2+a.out.length+9≤4*n^2+1+(t+1)*roundCost n c
    rw [Nat.succ_mul t]
    change (reprice p.1 xs E.src E.dst a.prices).2≤n^2*(distanceCharge n (treeCap n)+6) at hr
    have hpay:p.2+(reprice p.1 xs E.src E.dst a.prices).2+a.out.length+9≤roundCost n c := by unfold roundCost; omega
    omega
theorem graphForest_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c)
    (xs:List X) (hv:∀u,u∈xs) (hl:xs.length=Fintype.card X) (hx:xs.Nodup) (o:X) {G:SimpleGraph X}
    (H:Represents (edgeVal e) G) (hg:G.Connected) (hn:2≤Fintype.card X) :
    (graphForest e c xs o).2≤forestCost (Fintype.card X) c := by
  let E:=names H
  let _ :=active H hg hn
  have h:=runRounds_work e c he xs hv hl o E H hg hn _ (arcs_order _ xs hv hx) (arc_card _) _ le_rfl
  exact Nat.add_le_add_right (Nat.add_le_add (arcs_work e c he xs hl) h) 5
theorem meteredForest_work (g:Adj X) (xs:List X) (hv:∀u,u∈xs) (hl:xs.length=Fintype.card X)
    (hx:xs.Nodup) (o:X) {G:SimpleGraph X} (H:Represents g G) (hg:G.Connected) (hn:2≤Fintype.card X) :
    (meteredForest g xs o).2≤forestCost (Fintype.card X) 1 :=
  graphForest_work (sourceEdge g) 1 (fun _ _=>le_rfl) xs hv hl hx o H hg hn

#print axioms arcs_order
#print axioms demands_supply
#print axioms depthQ_value
#print axioms pickerQ_val
#print axioms pickerQ_work
#print axioms runRounds_val
#print axioms meteredForest_val
#print axioms runRounds_work
#print axioms graphForest_work
#print axioms meteredForest_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
