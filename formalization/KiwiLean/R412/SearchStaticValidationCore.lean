import KiwiLean.R412.SearchStaticRawAxis
import KiwiLean.R412.SearchStaticAxisCost
import KiwiLean.R412.SearchStaticHostFlags
import KiwiLean.R412.SearchStaticGrowthCircuit

/-! ## SearchStaticAxisEnvelope -/
section
/-! Genuine finite-store envelope for the axis machine built from one
candidate. The label table need not pass any consistency or validity test. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
def assembledCap (h m c D t:ℕ) :=
  (m+1)+D+1000000*extent h+2*m+(3*(m^2+2*m+6)+(2*m+1)+6)+travelCost m c (m^2) D+(c+2*(3*t+3)+6)
def assembleFee (m c D t:ℕ) := buildRailCost m c (3*t+3+5)+m^2+intervalTicks D m+8
theorem assemble_cost (b:Shape h) (a:b.Cells) (edge:EdgeQ (b.Points (X:=Fin n))) (c r D:ℕ)
    (xs:List (b.Points (X:=Fin n))) (full:∀x,x∈xs) (size:xs.length=Fintype.card (b.Points (X:=Fin n)))
    (eCost:∀x y,(edge x y).2≤c) (tb:TagTable b n) (base:b.Palette) :
    let m:=Fintype.card (b.Points (X:=Fin n));let z:=assembleAxis b a edge c r D xs tb base
    z.2≤assembleFee m c D tb.length ∧ AxisBud z.1.2 D xs (assembledCap h m c D tb.length) := by
  let m:=Fintype.card (b.Points (X:=Fin n));let p:=maskBit b a tb base
  let db:=buildRail edge c xs p r;let l:b.Points (X:=Fin n):=.inr (b.ruledFrom a);let v:b.Points (X:=Fin n):=.inr (b.ruledTo a)
  let length:=(deskDist db.1 l v).1
  have E:db.1.desk.length=m^2:=(buildRail_size ..).trans (congrArg (·^2) size)
  have L:length≤m:=((buildRail_spec edge c xs full p r).2.2 v l).le.trans (rank_cap ..)
  have T (x:b.Points (X:=Fin n)) : (readTagAt b tb base x).2≤3*tb.length+3 := by
    have H:=pegRead_work (base,0) x tb;change (pegRead _ _ _).2+2≤_;omega
  have Q (x:b.Points (X:=Fin n)) : (p x).2≤3*tb.length+3+5:=Nat.add_le_add_right (T x) 5
  have B:=buildRail_work edge c xs size p _ Q r
  have F:(deskDist db.1 l v).2≤m^2:=(ForestRead.fetch_cost (v,l) _).trans_eq E
  have I:(intervalQ D length).2 ≤ intervalTicks D m:=(intervalQ_work ..).trans (by unfold intervalTicks;gcongr)
  let M:=assembledCap h m c D tb.length
  have A:travelCost m c (m^2) D≤M:=by unfold M assembledCap;omega
  have K:(intervalQ D length).1≤m+1:=(intervalQ_val ..).le.trans ((intervals_cap ..).trans (Nat.add_le_add_right L 1))
  refine ⟨?_,?_⟩
  · change db.2+(deskDist db.1 l v).2+(intervalQ D length).2+8≤_;unfold assembleFee
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add B F) I) _
  constructor
  · change (intervalQ D length).1≤M;unfold M assembledCap;omega
  · change D≤M;unfold M assembledCap;omega
  · change 1000000*extent h≤M;unfold M assembledCap;omega
  · change xs.length≤M;change xs.length=m at size;unfold M assembledCap;omega
  · intro x;have Z:=railHalf_bounds edge c xs full p r l v x;rw [size] at Z
    change (railHalf db.1 l v x).1.cap≤M ∧ (railHalf db.1 l v x).2≤M
    change (railHalf db.1 l v x).1.cap≤2*m ∧ (railHalf db.1 l v x).2≤3*(m^2+2*m+6)+(2*m+1)+6 at Z
    exact ⟨Z.1.trans (by unfold M assembledCap;omega),Z.2.trans (by unfold M assembledCap;omega)⟩
  · intro i
    have T:=railStop_work edge c eCost db.1 xs size l v D length i.val L
      (show i.val≤ProjectionAxis.intervals D length from (Nat.le_of_lt_succ i.isLt).trans_eq (intervalQ_val ..))
    rw [E] at T;exact T.trans A
  · intro x y;have X:=T x;have Y:=T y;have Z:=eCost x y
    change (edge x y).2+(readTagAt b tb base x).2+(readTagAt b tb base y).2+6≤M
    unfold M assembledCap;omega
#print axioms assemble_cost
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end


/-! ## SearchStaticRowFilter -/
section
/-! Raw static filter and host-only prechecks. Only sorted finite host data
are advice. All source-dependent tag/rail decisions are actually evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open SimpleGraph
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Spread
variable {h n:ℕ} {V E:Type}
def fixedPlanGate (b:Shape h) : Bool := by
  classical
  exact decide ((∀ l m:b.RawRays,b.ends.src l=b.ends.src m→b.ends.dst l=b.ends.dst m→l=m) ∧
    (∀ l m:b.RawRays,b.ends.src l=b.ends.src m→b.localEnd l.1.val (b.tailPeg l)=b.localEnd l.1.val (b.tailPeg m)))
def planGate (b:Shape h) (t:TagTable b n) (base:b.Palette) :=
  let v:=allQ (fun l:b.RawRays=>let q:=readTagAt b t base (.inr (b.tailPeg l));(decide (q.1=b.ends.src l),q.2+4))
    b.standardPrint.rays.names
  both (fixedPlanGate b,2) v
theorem planGate_iff (b:Shape h) (t:TagTable b n) (base:b.Palette) :
    (planGate b t base).1=true↔b.PlanChecks (fun x=>(readTagAt b t base x).1) := by
  simp only [planGate,both_true,fixedPlanGate,decide_eq_true_iff,allQ_iff,b.standardPrint.rays.full,true_implies,
    Shape.PlanChecks,Shape.localProject,Sum.inr.injEq]
  tauto
theorem planGate_work (b:Shape h) (t:TagTable b n) (base:b.Palette) :
    (planGate b t base).2≤2+(b.standardPrint.rays.names.length*((3*t.length+1+2+4)+2)+1)+3 := by
  let f:=fun l:b.RawRays=>let q:=readTagAt b t base (.inr (b.tailPeg l));(decide (q.1=b.ends.src l),q.2+4)
  have w (l:b.RawRays) : (f l).2≤3*t.length+1+2+4 := by
    change (pegRead (base,0) ((Sum.inr (b.tailPeg l)):b.Points (X:=Fin n)) t).2+2+4≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right (pegRead_work _ _ _) 2) 4
  exact Nat.add_le_add_right (Nat.add_le_add_left (allQ_work f _ w b.standardPrint.rays.names) 2) 3
theorem graphPass (b:Shape h) (g:Adj (Fin n)) (G:SimpleGraph (Fin n)) (H:Represents g G) (c:b.Clues (Fin n)) :
    Shape.graphChecks (b.augmented g c) := by
  have B:=every_augmented b g G H c
  refine ⟨fun x y h=>(B y x).mpr ((B x y).mp h).symm,?_⟩
  intro x;cases e:b.augmented g c x x
  · rfl
  · exact False.elim ((Hair.graph G c.1).loopless.irrefl x ((B x x).mp e))
def localAxisGate (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) :=
  let b:=z.2.key;let A:=rowAxis rows o z t base a
  let q:=axisQ A.1.2 (distanceUnit h b.level.val z.1.val) (b.points (List.finRange n));(q.1,A.2+q.2+3)
def physicalGate (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) :=
  let a:=firstGate H z
  if !a.1 then (false,a.2+2) else
  let b:=z.2.key;let t:=tagCells rows o z
  match (Executable.rawNodes b).head?,t.1 with
  | some root,some data=>
    let v:=both (planGate b data (b.pegTag root)) (allQ (localAxisGate rows o z data (b.pegTag root)) b.standardWords.edges)
    (v.1,a.2+t.2+v.2+7)
  | _,_ =>(false,a.2+t.2+3)
#print axioms graphPass
#print axioms planGate_iff
#print axioms planGate_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


/-! ## SearchStaticGateEquiv -/
section
/-! Correctness of the machine's accept/reject bit on every candidate,
without requiring the candidate to describe the actual auxiliary embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open SimpleGraph
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {h n:ℕ} {V E:Type}
private theorem preparation {X:Type} [Fintype X] [DecidableEq X] (b:Shape h) (g:Adj X)
    (xs:List X) (c:b.Clues X) (d:ℕ) :
    (b.prepareRow g xs c d).isSome=true ↔ ∃t,b.colourTable g xs c d=some t ∧
      b.rowChecks g xs c d (fun x=>(t x).1) := by
  cases Q:b.colourTable g xs c d with
  | none=>simp [Shape.prepareRow,Q]
  | some t=>
    by_cases H:b.rowChecks g xs c d (fun x=>(t x).1) <;> simp [Shape.prepareRow,Q,H]
private theorem program_accepts {X:Type} [Fintype X] [DecidableEq X] (H:Diagram V E) (g:Adj X)
    (o:X) (xs:List X) (hx:∀x,x∈xs) (i:Input h X) :
    (program (H₀:=H) g o xs hx i).isSome=true ↔
    ((∃p,placementBook H i.1.2.1=some p) ∧ Nonempty i.1.2.1.Cells) ∧
      (i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val).isSome=true := by
  classical
  cases HP:placementBook H i.1.2.1 with
  | none=>simp [program,HP]
  | some p=>
    by_cases C:Nonempty i.1.2.1.Cells
    · cases P:i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val <;> simp [program,HP,C,P]
    · simp [program,HP,C]
private theorem body_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (data:TagTable z.2.key n)
    (base:z.2.key.Palette) (G:SimpleGraph (Fin n)) (HG:Represents (edgeVal (rowEdge rows)) G) :
    (both (planGate z.2.key data base) (allQ (localAxisGate rows o z data base) z.2.key.standardWords.edges)).1=true ↔
      z.2.key.rowChecks (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val (fun x=>(readTagAt z.2.key data base x).1) := by
  have P:=graphPass z.2.key (edgeVal (rowEdge rows)) G HG (clues o z.2)
  rw [both_true,planGate_iff,allQ_iff]
  change _ ∧ (∀e,e∈_→(axisQ _ _ _).1=true) ↔ _
  simp only [rowAxis_check,z.2.key.standardWords_covers,true_implies,Shape.rowChecks,P,true_and]
theorem physical_gate_exact (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (hz:z∈(storedSerial h (List.finRange n)).1) (scr:z.2.key.Script) (G:SimpleGraph (Fin n)) (HG:Represents (edgeVal (rowEdge rows)) G) :
    (physicalGate H rows o z).1=true ↔
      (program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange ⟨serialMean o z,scr⟩).isSome=true := by
  let b:=z.2.key;let g:=edgeVal (rowEdge rows);let xs:=List.finRange n;let c:=clues o z.2
  rw [program_accepts]
  change _ ↔ ((∃p,placementBook H b=some p) ∧ Nonempty b.Cells) ∧ (b.prepareRow g xs c z.1.val).isSome=true
  rw [← firstGate_exact H xs o z hz,preparation]
  cases A:(firstGate H z).1 with
  | false=>simp [physicalGate,A]
  | true=>
    let ls:=b.points xs
    have Q:=(tagCells_val rows o z)
    change (tagCells rows o z).1=(b.colourTable g xs c z.1.val).map (fun f=>ls.map (fun x=>(x,f x))) at Q
    cases C:(Executable.rawNodes b).head? with
    | none=>
      have t:b.colourTable g xs c z.1.val=none:=by simp [Shape.colourTable,C]
      simp only [t,Option.map_none] at Q
      simp [physicalGate,A,Q,t,show (Executable.rawNodes z.2.key).head?=none from C]
    | some r=>
      let f:=b.colourFrom g xs c z.1.val r
      let data:=ls.map (fun x=>(x,f x))
      have t:b.colourTable g xs c z.1.val=some f:=by simp [Shape.colourTable,C,f]
      have T:(tagCells rows o z).1=some data:=by simpa only [t,Option.map_some,data] using Q
      have V:=body_exact rows o z data (b.pegTag r) G HG
      have R:(fun x=>(readTagAt b data (b.pegTag r) x).1)=(fun x=>(f x).1):=
        funext (readTagAt_map b ls (b.points_complete List.mem_finRange) (b.pegTag r) f)
      rw [R] at V
      simpa only [physicalGate,A,Bool.not_true,Bool.false_eq_true,ite_false,T,
        show (Executable.rawNodes z.2.key).head?=some r from C,t,Option.some.injEq,exists_eq_left',true_and] using V
theorem tape_gate_exact (H:Diagram V E) (bits:List Bool) (o:Fin n) (z:SerialCell h (Fin n))
    (hz:z∈(storedSerial h (List.finRange n)).1) (scr:z.2.key.Script) (G:SimpleGraph (Fin n)) (HG:Represents (flatAdj bits) G) :
    (physicalGate H (tapeCells n bits).1 o z).1=true ↔
      (program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange ⟨serialMean o z,scr⟩).isSome=true := by
  have Ht:Represents (edgeVal (rowEdge (tapeCells n bits).1)) G := by rw [tapeCells_eq];exact HG
  have P:=physical_gate_exact H (tapeCells n bits).1 o z hz scr G Ht
  rwa [tapeCells_eq] at P
#print axioms physical_gate_exact
#print axioms tape_gate_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end


/-! ## SearchStaticFilterFee -/
section
/-! Raw filter budget is uniform over all enumerated guess records. The
number of accepted codes or existence of a successful optimizer is unused. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ} {V E:Type}
def highLevel (h:ℕ) := Finset.univ.sup (fun b:Shape h=>growth h^b.level.val)
def highD (h n:ℕ) := 10^6*h^2*(highLevel h*(4*n))
def shelfRays (h:ℕ) := Finset.univ.sup (fun b:Shape h=>b.standardPrint.rays.names.length)
def shelfAxes (h:ℕ) := Finset.univ.sup (fun b:Shape h=>b.standardWords.edges.length)
def localFee (h n:ℕ) :=
  let m:=n+4*h;let c:=edgeToll m;let d:=highD h n
  assembleFee m c d m+axisTicks (assembledCap h m c d m)+3
def candidateFee (h n:ℕ) :=
  let m:=n+4*h;let p:=2+(shelfRays h*((3*m+1+2+4)+2)+1)+3
  (3*(Executable.stock h).shape.length+2+4)+tableCap h n+
    (p+(shelfAxes h*(localFee h n+2)+1)+3)+9
theorem fieldBudget (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (t:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells)
    (len:t.length≤n+4*h) : (localAxisGate rows o z t base a).2≤localFee h n := by
  let b:=z.2.key;let m:=Fintype.card (b.Points (X:=Fin n));let M:=n+4*h;let xs:=b.points (List.finRange n)
  let d:=distanceUnit h b.level.val z.1.val;let e:=hairProbe rows z.2.pegs o;let c:=edgeToll m
  have full:∀x,x∈xs:=b.points_complete List.mem_finRange
  have size:xs.length=m:=listing_size _ full (points_unique b _ (List.nodup_finRange n))
  have card:m=n+Fintype.card b.Nodes:=by change Fintype.card (Fin n⊕b.Nodes)=_;rw [Fintype.card_sum,Fintype.card_fin]
  have up:m≤M:=by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have peg:z.2.pegs.length=Fintype.card b.Nodes:=(true_word_sizes h _ z hz).1
  have eh:∀x y,(e x y).2≤c:=hairProbe_work rows z.2.pegs o m
    (hr.trans (Nat.pow_le_pow_left (by omega) _)) (le_trans peg.le (by omega))
  have DD:z.1.val≤4*n:=by have J:=z.1.isLt;change _<4*Fintype.card (Fin n)+1 at J;simpa only [Fintype.card_fin] using Nat.le_of_lt_succ J
  have dd:d≤highD h n:=by
    have H:growth h^b.level.val≤highLevel h:=Finset.le_sup (f:=fun a:Shape h=>growth h^a.level.val) (Finset.mem_univ _)
    dsimp [d,distanceUnit,highD];gcongr
  have Z:=assemble_cost b a e c (searchRadius h b.level.val z.1.val) d xs full size eh t base
  let cap:=assembledCap h m c d t.length
  have U:cap≤assembledCap h M (edgeToll M) (highD h n) M:=by
    dsimp only [cap,c,assembledCap,travelCost,walkStep,intervalTicks,edgeToll];gcongr
  have B:assembleFee m c d t.length≤assembleFee M (edgeToll M) (highD h n) M:=by
    dsimp only [assembleFee,buildRailCost,StoredHalo.bill,intervalTicks,c,edgeToll];gcongr
  have V:=axisQ_work _ _ _ cap Z.2
  exact Nat.add_le_add_right (Nat.add_le_add (Z.1.trans B) (V.trans (by dsimp only [axisTicks];gcongr))) 3
theorem candidate_work (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) : (physicalGate H rows o z).2≤candidateFee h n := by
  let b:=z.2.key;let m:=n+4*h;let X:=b.points (List.finRange n)
  have A: (firstGate H z).2≤3*(Executable.stock h).shape.length+2+4:=by
    have W:=hostAt_work H _ o z hz;cases S:(hostAt H z).1 <;> simp only [firstGate,S] <;> omega
  have T:=tagCells_cost rows o z hr hz
  cases F:(firstGate H z).1 with
  | false=>simp only [physicalGate,F,Bool.not_false,ite_true];dsimp only [candidateFee];omega
  | true=>
    cases R:(Executable.rawNodes b).head? with
    | none=>simp only [physicalGate,F,Bool.not_true,Bool.false_eq_true,ite_false,show (Executable.rawNodes z.2.key).head?=none from R];dsimp only [candidateFee];omega
    | some root=>
      cases N:(tagCells rows o z).1 with
      | none=>simp only [physicalGate,F,Bool.not_true,Bool.false_eq_true,ite_false,N,show (Executable.rawNodes z.2.key).head?=some root from R];dsimp only [candidateFee];omega
      | some t=>
        have Q:=tagCells_val rows o z;rw [N] at Q
        have len:t.length≤m:=by
          simp only [Shape.colourTable,show (Executable.rawNodes z.2.key).head?=some root from R,Option.map_some,Option.some.injEq] at Q
          rw [Q,List.length_map]
          exact (listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))).le.trans
            (by simpa only [Fintype.card_fin] using augmented_size b (Fin n))
        have rays:b.standardPrint.rays.names.length≤shelfRays h:=Finset.le_sup (f:=fun a:Shape h=>a.standardPrint.rays.names.length) (Finset.mem_univ _)
        have axes:b.standardWords.edges.length≤shelfAxes h:=Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ _)
        have p:=(planGate_work b t (b.pegTag root)).trans (show _≤2+(shelfRays h*((3*m+1+2+4)+2)+1)+3 from by gcongr)
        have q:=(allQ_work _ _ (fun a=>fieldBudget rows o z hr hz t (b.pegTag root) a len) b.standardWords.edges).trans
          (show _≤shelfAxes h*(localFee h n+2)+1 from by gcongr)
        simp only [physicalGate,F,Bool.not_true,Bool.false_eq_true,ite_false,N,show (Executable.rawNodes z.2.key).head?=some root from R,both]
        dsimp only [b] at p q
        unfold candidateFee;change _≤(3*(Executable.stock h).shape.length+2+4)+tableCap h n+(2+(shelfRays h*((3*m+1+2+4)+2)+1)+3+(shelfAxes h*(localFee h n+2)+1)+3)+9;omega
#print axioms fieldBudget
#print axioms candidate_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end


/-! ## SearchStaticAllFilters -/
section
/-! Load the bare graph and check its entire original shape/owner/script
list in the actual order. Semantics includes every failure, while the
fixed-host bit bound charges every tested rail and address traversal. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open SimpleGraph
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ} {V E:Type}
theorem candidateFee_growth (h:ℕ) : VisitGrowth id (candidateFee h) := by
  let c:=fun a:ℕ=>Growing.constant (s:=(id:ℕ→ℕ)) a
  let n:=Growing.source (id:ℕ→ℕ)
  let m:=n+c (4*h);let e:=4*m^2+5*m+12;let d:=c (10^6*h^2)*(c (highLevel h)*(4*n))
  let p:=4*(m+2)^6
  let halo:=p+m*(m*(m+m^2+4)+m+2)+p*(2*m+3)
  let div:=(1+32*(2*d+4))+(2*(32*d)+4+m*(4*(32*d)+8)+2)+3
  let walk:=1+m*(((e+2*m+4)+2*(m^2)+5)+4)+5
  let travel:=1+m*walk+((1+32*(2*d+4))+(1+(32*d)*(2*(m+1)+4))+5)+div+2*(2*(m+1)+1)+9
  let span:=(m+1)+d+c (1000000*extent h)+2*m+(3*(m^2+2*m+6)+(2*m+1)+6)+travel+(e+2*(3*m+3)+6)
  let build:=m*((3*m+3+5)+m+3)+2*(halo+4*(m+2)^6+m^2+8)*(e+1)+5
  let check:=fun (M:Growing (id:ℕ→ℕ))=>let k:=3000*(M+1)
    8*(M+1)^2+(9*M+21)+(2*k+3)+2*(M*(2*k+5)+1)+(M*(k+2)+2)+(M*(M*(2*M+5)+3)+1+(M*(M+4)+1)+3)+30
  let fee:=(build+m^2+div+8)+check span+3
  let plan:=2+(c (shelfRays h)*((3*m+1+2+4)+2)+1)+3
  let tags:Growing id:=⟨tableCap h,tableCap_growth h⟩
  let result:=c (3*(Executable.stock h).shape.length+2+4)+tags+
    (plan+(c (shelfAxes h)*(fee+2)+1)+3)+9
  exact result.bound
def runFilters (H:Diagram V E) (bits:List Bool) (o:Fin n) (h:ℕ) :=
  let a:=tapeCells n bits;let p:=listPrograms h (List.finRange n)
  let z:=wholeList (fun q:RawPage h (Fin n)=>physicalGate H a.1 o q.1) p.1
  (z.1,a.2+p.2+z.2+5)
private theorem in_serial {X:Type} [Fintype X] (h:ℕ) (xs:List X) (p:RawPage h X) (hp:p∈(listPrograms h xs).1) :
    p.1∈(storedSerial h xs).1 := by
  simp only [listPrograms,emitBlocks_val] at hp
  obtain ⟨z,hz,hp⟩:=List.mem_flatMap.mp hp
  simp only [physicalCopies,mapRecords_val,List.mem_map] at hp
  obtain ⟨q,_,rfl⟩:=hp;exact hz
theorem runFilters_exact (H:Diagram V E) (bits:List Bool) (o:Fin n) (h:ℕ)
    (G:SimpleGraph (Fin n)) (hg:Represents (flatAdj bits) G) :
    (runFilters H bits o h).1.map (fun p=>(inputOf o p.1,p.2)) =
      (pages ((Executable.stock h).serial o (List.finRange n))).map (fun i=>(i,(program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i).isSome)) := by
  simp only [runFilters,wholeList_val,List.map_map]
  rw [←listPrograms_val h (List.finRange n) o,List.map_map]
  apply List.map_congr_left;intro p hp
  have E:=tape_gate_exact H bits o p.1 (in_serial h _ p hp) p.2.1 G hg
  exact congrArg (fun (t:Bool)=>(inputOf o p,t)) (Bool.eq_iff_iff.mpr E)
theorem runFilters_budget (H:Diagram V E) (h:ℕ) : ∃k,∀ (n:ℕ) (bits:List Bool) (o:Fin n),bits.length=n^2→
    (runFilters H bits o h).2≤(n+2)^k := by
  obtain ⟨a,A⟩:=listPrograms_work h
  have c:=candidateFee_growth h;let s:=(id:ℕ→ℕ);let lit:=fun k:ℕ=>VisitGrowth.const (r:=s) k
  let t:=VisitGrowth.self s;have p:=(t.add (lit 2)).pow a
  have len:=((t.add (lit 2)).pow (degree h)).mul (lit (scriptBound h))
  have both:=((lit 1).add (len.mul (c.add (lit 4))))
  have F:VisitGrowth id (fun n=>arcEntryCost n (tapeReadCost n)):=by
    let x:=Growing.source (id:ℕ→ℕ);let y:=3*x^2+2+220*(x+2)^2
    exact ((x+1)^2*(y+10)+x+3).bound
  obtain ⟨k,K⟩:=((F.add p).add both).add (lit 5)
  refine ⟨k,?_⟩;intro n bits o len
  have P:=A (List.finRange n) o (by simp);let cell:=tapeCells n bits
  have Z:=tapeCells_work n bits len.le
  let keys:=listPrograms h (List.finRange n)
  have fee (q:RawPage h (Fin n)) (hq:q∈keys.1) : (physicalGate H cell.1 o q.1).2≤candidateFee h n:=
    candidate_work H cell.1 o q.1 Z.1.le (in_serial h _ q hq)
  have Q:=wholeList_work _ _ _ fee
  have U:keys.2≤(n+2)^a:=by simpa only [Fintype.card_fin] using P
  have E:=congrArg List.length (rawSerial_eq h (List.finRange n) o);rw [List.length_map] at E
  have K0:(storedSerial h (List.finRange n)).1.length≤(n+2)^(degree h):=
    E.le.trans (by simpa only [Fintype.card_fin] using Executable.serial_polynomial h o (List.finRange n) (by simp))
  have L:keys.1.length≤(n+2)^(degree h)*scriptBound h:=
    (emitBlocks_size physicalCopies _ (scriptBound h) (fun z _=>(physicalCopies_bounds z).2)).trans (Nat.mul_le_mul_right _ K0)
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add Z.2 U) (Q.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ L) 1))) 5).trans (K n)
#print axioms runFilters_exact
#print axioms runFilters_budget
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end
