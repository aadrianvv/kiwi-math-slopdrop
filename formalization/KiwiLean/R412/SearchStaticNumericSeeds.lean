import KiwiLean.R412.SearchStaticSeedCalc
import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchForestActualDeck
import KiwiLean.R412.SearchRawLP

/-! ## SearchStaticScaleBank -/
section
/-! Compute every genuine scale and store its bits once. Reads use successive
ordinals and return 1 beyond the top level, which is exactly the original
clipped exponent for such an index, not an oracle estimate. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
def lastAt (b n:ℕ) := scaleLast b (lit n) ()
def scaleAt (b n j:ℕ) :=
  let v:=scaleEntry b (lit n) (lit j) ();let z:=unaryBits v.1;(z.1,v.2+z.2+4)
theorem lastAt_val (b n:ℕ) : (lastAt b n).1=ScaleTable.last n b:=scaleLast_val ..
theorem scaleAt_val (b n j:ℕ) : (value (scaleAt b n j).1:ℚ)=ScaleTable.entry n b j := by
  change (value (unaryBits _).1:ℚ)=_;rw [unaryBits_val];exact scaleEntry_val ..
theorem scaleAt_budget (b:ℕ) : ∃k,∀n,0<n→∀j,j≤ScaleTable.last n b→
    (scaleAt b n j).1.length+(scaleAt b n j).2≤(n+2)^k := by
  let A : Type := Sigma (fun a : { i : ℕ // 0 < i } => Fin (ScaleTable.last a.val b+1))
  let s:A→ℕ:=fun x=>x.1.val
  let n:UCalc A:=copyU s;let j:UCalc A:=copyU (fun x=>x.2.val)
  have hn:Metered s n:=copyU_ok (VisitGrowth.self _)
  have L:=last_ok hn b
  have hj:Metered s j:=copyU_ok (L.1.mono fun x=>by
    rw [scaleLast_val];exact Nat.le_of_lt_succ x.2.isLt)
  have H:=entry_ok hn hj b (fun x=>x.1.property)
  let k:=fun t:ℕ=>VisitGrowth.const (r:=s) t
  have u:=(k 1).add (H.1.mul ((k 25).mul (H.1.add (k 3)) |>.add (k 4)))
  obtain ⟨K,hK⟩:=H.1.succ.add ((H.2.add u).add (k 4))
  refine ⟨K,?_⟩;intro n' hpos j' hj'
  let x:A:=⟨⟨n',hpos⟩,⟨j',Nat.lt_succ_of_le hj'⟩⟩
  let v:=scaleEntry b n j x;have Z:=unaryBits_bounds v.1
  exact (Nat.add_le_add Z.1 (Nat.add_le_add_right (Nat.add_le_add_left Z.2 v.2) 4)).trans (hK x)
def scaleCollect (m fee:ℕ) (u:Fin m→Word×ℕ) : List Word×ℕ :=
  let r:=physicalRange m;let a:=wholeList u r.1;let z:=mapRecords Prod.snd a.1
  (z.1,fee+r.2+a.2+z.2+6)
theorem scaleCollect_fee (m fee per:ℕ) (u:Fin m→Word×ℕ) (hu:∀i,(u i).2≤per) :
    (scaleCollect m fee u).1.length+(scaleCollect m fee u).2≤
      m+(fee+8*(m+1)^2+(1+m*(per+4))+(4*m+1)+6) := by
  let r:=physicalRange m;let a:=wholeList u r.1;let z:=mapRecords Prod.snd a.1
  have LR:r.1.length=m:=by simp only [r,physicalRange_val,List.length_finRange]
  have LA:a.1.length=m:=by simp only [a,wholeList_val,List.length_map,LR]
  have LZ:z.1.length=m:=by simp only [z,mapRecords_val,List.length_map,LA]
  have HC:=wholeList_work u r.1 per (fun i _=>hu i)
  rw [LR] at HC
  have CZ:z.2=4*m+1:=by rw [← LA];exact mapRecords_cost .. 
  change z.1.length+(fee+r.2+a.2+z.2+6)≤_
  rw [LZ,CZ]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (physicalRange_cost m) fee) HC) _) _) m
def scaleBank (b n:ℕ) :=
  let l:=lastAt b n;scaleCollect (l.1+1) l.2 (fun k=>scaleAt b n k.val)
theorem scaleBank_val (b n:ℕ) :
    (scaleBank b n).1=(List.range (ScaleTable.last n b+1)).map (fun i=>(scaleAt b n i).1) := by
  simp only [scaleBank,scaleCollect,mapRecords_val,wholeList_val,physicalRange_val,List.map_map]
  apply List.ext_getElem
  · simp [lastAt_val]
  · intro i hi hj;simp
def scaleRead (bank:List Word) (j:ℕ) := let q:=ordinalRead bank j;let z:=q.1.getD [true];(z,q.2+z.length+3)
theorem scaleRead_val (b n j:ℕ) : (value (scaleRead (scaleBank b n).1 j).1:ℚ)=ScaleTable.entry n b j := by
  simp only [scaleRead,ordinalRead_val,scaleBank_val,List.getElem?_map]
  by_cases H:j<ScaleTable.last n b+1
  · rw [List.getElem?_eq_getElem (by simpa using H),List.getElem_range];exact scaleAt_val ..
  · have K:ScaleTable.last n b≤j:=by omega
    rw [List.getElem?_eq_none (by simpa using (by omega:ScaleTable.last n b+1≤j))]
    simp [ScaleTable.entry,Nat.sub_eq_zero_of_le K,value]
theorem ordinalRead_scan {A:Type} (l:List A) (j:ℕ) : (ordinalRead l j).2≤3*l.length+2 := by
  induction l generalizing j with
  | nil=>simp [ordinalRead]
  | cons a l ih=>cases j with
    | zero=>simp [ordinalRead]
    | succ i=>have H:=ih i;simp only [ordinalRead,List.length_cons,Nat.mul_succ];omega
#print axioms scaleAt_budget
#print axioms scaleRead_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


/-! ## SearchStaticScaleEnvelope -/
section
/-! Global bounds include construction of the whole scale array and every
individual later ordinal scan, even for an out-of-range request. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
private theorem lastAt_growth (b:ℕ) :
    VisitGrowth id (fun n=>(lastAt b n).1) ∧ VisitGrowth id (fun n=>(lastAt b n).2) := by
  let f:UCalc ℕ:=copyU id
  exact last_ok (copyU_ok (VisitGrowth.self id) : Metered id f) b
theorem scaleBank_members (b:ℕ) : ∃k,∀n,0<n→∀z∈(scaleBank b n).1,z.length≤(n+2)^k := by
  obtain ⟨k,H⟩:=scaleAt_budget b
  refine ⟨k,?_⟩;intro n hn z hz;rw [scaleBank_val] at hz
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz
  exact (Nat.le_add_right ..).trans (H n hn i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
theorem scaleBank_budget (b:ℕ) : ∃k,∀n,0<n→
    (scaleBank b n).1.length+(scaleBank b n).2≤(n+2)^k := by
  obtain ⟨ta,A⟩:=scaleAt_budget b;have L:=lastAt_growth b
  let f:=fun n=>(lastAt b n).1+1;let u:=fun n=>(n+2)^ta;let c:=fun t:ℕ=>VisitGrowth.const (r:=(id:ℕ→ℕ)) t
  have F:VisitGrowth id f:=L.1.succ;have U:VisitGrowth id u:=((VisitGrowth.self id).add (c 2)).pow ta
  have R:=(c 8).mul (F.succ.pow 2)
  have W:=(c 1).add (F.mul (U.add (c 4)))
  have S:=((c 4).mul F).add (c 1)
  obtain ⟨k,H⟩:=F.add ((((L.2.add R).add W).add S).add (c 6))
  refine ⟨k,?_⟩;intro n hn
  have E (i:Fin (f n)) : (scaleAt b n i.val).2≤u n := by
    have I:i.val≤ScaleTable.last n b:=by
      have J:=Nat.le_of_lt_succ i.isLt
      exact J.trans (lastAt_val b n).le
    exact (Nat.le_add_left ..).trans (A n hn _ I)
  exact (scaleCollect_fee (f n) (lastAt b n).2 (u n) _ E).trans (H n)
theorem scaleLookup_budget (b:ℕ) : ∃k,∀n,0<n→∀j,
    (scaleRead (scaleBank b n).1 j).1.length+(scaleRead (scaleBank b n).1 j).2≤(n+2)^k := by
  obtain ⟨a,A⟩:=scaleBank_members b;obtain ⟨k,K⟩:=scaleBank_budget b
  let F:=((VisitGrowth.self id).add (VisitGrowth.const 2))
  obtain ⟨e,H⟩:=((F.pow a).add (((((VisitGrowth.const 3).mul (F.pow k)).add (VisitGrowth.const 2)).add (F.pow a)).add (VisitGrowth.const 3)))
  refine ⟨e,?_⟩;intro n hn j
  let bank:=(scaleBank b n).1
  let v:=ordinalRead bank j;let z:=v.1.getD [true]
  have C:v.2≤3*(n+2)^k+2:=(ordinalRead_scan bank j).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 ((Nat.le_add_right ..).trans (K n hn))) _)
  have Z:z.length≤(n+2)^a:=by
    cases L:v.1 with
    | none=>simpa only [z,L,Option.getD_none,List.length_cons,List.length_nil] using (Nat.one_le_pow a _ (by omega))
    | some t=>
      have R:bank[j]?=some t:=(ordinalRead_val ..).symm.trans L
      obtain ⟨h,hh⟩:=List.getElem?_eq_some_iff.mp R
      have P:=A n hn t (hh ▸ List.getElem_mem h)
      simpa only [z,L,Option.getD_some] using P
  exact (Nat.add_le_add Z (Nat.add_le_add_right (Nat.add_le_add C Z) 3)).trans (H n)
#print axioms scaleBank_budget
#print axioms scaleLookup_budget
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end


/-! ## SearchStaticPriceSeeds -/
section
/-! Compute the LP spread allowance, distortion factor, tree denominator and
measured label count on tapes. The two host indices are the only constants
that may be compiled into this circuit. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork Spread
variable {A:Type} {s:A→ℕ}
def costU (h i:ℕ) (n D:UCalc A) :=
  let twice:=op2 unaryMul (lit 2) n
  let levels:=op2 ceilingLog (lit 2) twice
  let cube:=op2 unaryPow levels (lit 3)
  let allowance:=op2 unaryMul (lit (4*55296+4)) cube
  let unit:=op2 unaryMul (lit (10^6*h^2)) (op2 unaryMul (lit (growth h ^ i)) D)
  op2 unaryMul (op2 unaryMul (lit (10^14*(directions h+1)^8*(extent h)^2)) allowance) unit
theorem costU_val (h i:ℕ) (n D:UCalc A) (x:A) : (costU h i n D x).1=
    10^14*(directions h+1)^8*(extent h)^2*Stretch.allowance 55296 3 (n x).1*distanceUnit h i (D x).1 := by
  simp only [costU,op2,lit,(unaryMul_val ..).1,unaryPow_val,ceilingLog_val,Stretch.allowance,Perturbation.levels,distanceUnit]
theorem costU_ok (h i:ℕ) (n D:UCalc A) (N:Metered s n) (d:Metered s D) : Metered s (costU h i n D) :=
  times_ok (times_ok (lit_ok _) (times_ok (lit_ok _) (power_const_ok (log_ok (lit_ok _) (times_ok (lit_ok _) N)) 3)))
    (times_ok (lit_ok _) (times_ok (lit_ok _) d))
def toWord (q:UCalc A) (x:A) := let a:=q x;let z:=unaryBits a.1;(z.1,a.2+z.2+4)
theorem toWord_val (q:UCalc A) (x:A) : value (toWord q x).1=(q x).1:=unaryBits_val _
theorem toWord_ok (q:UCalc A) (H:Metered s q) :
    VisitGrowth s (fun a=>(toWord q a).1.length) ∧ VisitGrowth s (fun a=>(toWord q a).2) := by
  let k:=fun c:ℕ=>VisitGrowth.const (r:=s) c
  have C:=(k 1).add (H.1.mul (((k 25).mul (H.1.add (k 3))).add (k 4)))
  exact ⟨H.1.succ.mono (fun x=>(unaryBits_bounds _).1),((H.2.add C).add (k 4)).mono
    (fun x=>Nat.add_le_add_right (Nat.add_le_add_left (unaryBits_bounds _).2 _) _)⟩
structure NumberSeeds where
  K:Word
  den:Word
  len:Word
def baseSeeds (h i n D labelCount:ℕ) : NumberSeeds×ℕ :=
  let p:=toWord (costU h i (lit n) (lit D)) ()
  let d:=toWord (op2 unaryPow (lit n) (lit 2)) ()
  let l:=toWord (lit labelCount) ()
  (⟨p.1,d.1,l.1⟩,p.2+d.2+l.2+6)
theorem baseSeeds_val (h i n D l:ℕ) :
    value (baseSeeds h i n D l).1.K=10^14*(directions h+1)^8*(extent h)^2*Stretch.allowance 55296 3 n*distanceUnit h i D ∧
    value (baseSeeds h i n D l).1.den=n^2 ∧ value (baseSeeds h i n D l).1.len=l := by
  simp only [baseSeeds,toWord_val,costU_val,op2,unaryPow_val,lit,and_self]
theorem baseSeeds_growth (h i:ℕ) :
    ∃k,∀n D l,let z:=baseSeeds h i n D l;z.1.K.length+z.1.den.length+z.1.len.length+z.2≤(n+D+l+2)^k := by
  let A:=ℕ×ℕ×ℕ
  let s:A→ℕ:=fun x=>x.1+x.2.1+x.2.2
  let x:UCalc A:=copyU fun a=>a.1;let y:UCalc A:=copyU fun a=>a.2.1;let z:UCalc A:=copyU fun a=>a.2.2
  have X:Metered s x:=copyU_ok (VisitGrowth.small (fun a=>by dsimp [s];omega))
  have Y:Metered s y:=copyU_ok (VisitGrowth.small (fun a=>by dsimp [s];omega))
  have Z:Metered s z:=copyU_ok (VisitGrowth.small (fun a=>by dsimp [s];omega))
  have a:=toWord_ok _ (costU_ok h i x y X Y);have b:=toWord_ok _ (power_const_ok X 2);have c:=toWord_ok z Z
  obtain ⟨k,H⟩:=((a.1.add b.1).add c.1).add (((a.2.add b.2).add c.2).add (VisitGrowth.const 6))
  exact ⟨k,fun n D l=>H (n,D,l)⟩
#print axioms baseSeeds_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive BitWork ForestMeter Spread
open StaticMeter
variable {h D:ℕ} {b:Shape h} {X:Type} [Fintype X] [DecidableEq X] {g:Stretch.Cone.Run.Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem numeric_seed_reads (ord:b.WordOrder) (o:X) :
    let T:=w.write ord o;let m:=count (b:=b) (X:=X);let z:=baseSeeds h b.level.val m D T.labels.length
    (value z.1.K:ℚ)=T.K ∧ value z.1.den=T.den ∧ value z.1.len=T.labels.length ∧
    ∀j,(value (scaleRead (scaleBank (directions h) m).1 j).1:ℚ)=T.scale j := by
  let m:=count (b:=b) (X:=X);let T:=w.write ord o;let z:=baseSeeds h b.level.val m D T.labels.length
  have H:=baseSeeds_val h b.level.val m D T.labels.length
  change (value z.1.K:ℚ)=_ ∧ value z.1.den=_ ∧ value z.1.len=_ ∧ _
  refine ⟨congrArg ((↑):ℕ→ℚ) H.1,?_,H.2.2,fun j=>scaleRead_val _ _ j⟩
  exact H.2.1.trans (Fintype.card_fin _).symm
#print axioms numeric_seed_reads
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

end
