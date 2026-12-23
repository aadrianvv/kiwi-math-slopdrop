import KiwiLean.R412.RecoveredClueTags
import KiwiLean.R412.SearchForestPlanCore
/-! Raw static filter primitive: deterministic seam propagation with every
underlying adjacency/distance access metered. The old logical probe counter
is retained *exactly* alongside the additional physical operation ledger. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run Markers
variable {X E B:Type}
def seekQ {A:Type} (p:A→Bool×ℕ) : List A→(Option A×ℕ)×ℕ
  | [] => ((none,0),1)
  | a::as => let z:=p a
             if z.1 then ((some a,1),z.2+3) else
             let q:=seekQ p as;((q.1.1,q.1.2+1),z.2+q.2+4)
theorem seekQ_val {A:Type} (p:A→Bool×ℕ) (as:List A) :
    (seekQ p as).1=Recovery.seek (fun a=>(p a).1) as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases e:(p a).1 <;> simp [seekQ,Recovery.seek,e,ih]
theorem seekQ_work {A:Type} (p:A→Bool×ℕ) (as:List A) (C:ℕ) (H:∀a,(p a).2≤C) :
    (seekQ p as).2≤1+as.length*(C+4) := by
  induction as with
  | nil => simp [seekQ]
  | cons a as ih =>
    have h:=H a;rw [List.length_cons,Nat.succ_mul]
    cases e:(p a).1 <;> simp only [seekQ,e,Bool.false_eq_true,ite_false,ite_true] <;> omega
abbrev NatRead (X:Type) := X→X→ℕ×ℕ
def signQ (M:Measurements X E B) (d:NatRead X) (p:ℕ) (e:E) (x:X) :=
  let u:=d x (M.probe e);let v:=d (M.mark e) (M.probe e)
  (decide (u.1<v.1),u.2+v.2+3*p+5)
def flagQ (M:Measurements X E B) (d:NatRead X) (p D:ℕ) (x y:X) (e:E) :=
  let u:=d (M.mark e) x;let v:=d (M.mark e) y;let a:=signQ M d p e x;let b:=signQ M d p e y
  (decide (u.1≤100*D ∧ v.1≤100*D ∧ a.1≠b.1),u.2+v.2+a.2+b.2+2*p+8)
def crossQ (M:Measurements X E B) (d:NatRead X) (p D:ℕ) (x y:X) (seed:B) (seams:List E) :=
  let a:=seekQ (flagQ M d p D x y) seams
  match a.1.1 with
  | none => ((seed,a.1.2),a.2+3)
  | some e => let s:=signQ M d p e y;((M.sides e s.1,a.1.2),a.2+s.2+p+5)
theorem crossQ_val (M:Measurements X E B) (d:NatRead X) (p D:ℕ) (x y:X) (seed:B) (l:List E) :
    (crossQ M d p D x y seed l).1=Recovery.crossed M (fun x y=>(d x y).1) D x y seed l := by
  let f:=flagQ M d p D x y;let a:=seekQ f l
  have H:a.1=Recovery.seek (Recovery.flagged M (fun x y=>(d x y).1) D x y) l:=seekQ_val f l
  unfold Recovery.crossed;rw [←H]
  unfold crossQ
  change (match a.1.1 with
    | none => ((seed,a.1.2),a.2+3)
    | some e => ((M.sides e (signQ M d p e y).1,a.1.2),a.2+(signQ M d p e y).2+p+5)).1 = (((a.1.1.map (fun e=>M.sides e (signQ M d p e y).1)).getD seed),a.1.2)
  cases E:a.1.1 <;> rfl
def signCost (c p:ℕ) := 2*c+3*p+5
def flagCost (c p:ℕ) := 2*c+2*signCost c p+2*p+8
def crossCost (c p l:ℕ) := (1+l*(flagCost c p+4))+signCost c p+p+5
theorem signQ_work (M:Measurements X E B) (d:NatRead X) (c p:ℕ) (hd:∀x y,(d x y).2≤c) (e:E) (x:X) :
    (signQ M d p e x).2≤signCost c p := by
  have a:=hd x (M.probe e);have b:=hd (M.mark e) (M.probe e);change (d x (M.probe e)).2+(d (M.mark e) (M.probe e)).2+3*p+5≤2*c+3*p+5;omega
theorem flagQ_work (M:Measurements X E B) (d:NatRead X) (c p D:ℕ) (hd:∀x y,(d x y).2≤c) (e:E) (x y:X) :
    (flagQ M d p D x y e).2≤flagCost c p := by
  have a:=hd (M.mark e) x;have b:=hd (M.mark e) y
  have s:=signQ_work M d c p hd e x;have t:=signQ_work M d c p hd e y
  change (d (M.mark e) x).2+(d (M.mark e) y).2+(signQ M d p e x).2+(signQ M d p e y).2+2*p+8≤2*c+2*signCost c p+2*p+8;omega
theorem crossQ_work (M:Measurements X E B) (d:NatRead X) (c p D:ℕ) (hd:∀x y,(d x y).2≤c) (x y:X) (seed:B) (l:List E) :
    (crossQ M d p D x y seed l).2≤crossCost c p l.length := by
  let f:=flagQ M d p D x y;let a:=seekQ f l
  have q:a.2≤1+l.length*(flagCost c p+4):=seekQ_work f l _ (fun e=>flagQ_work M d c p D hd e x y)
  change (match a.1.1 with
    | none => ((seed,a.1.2),a.2+3)
    | some e => ((M.sides e (signQ M d p e y).1,a.1.2),a.2+(signQ M d p e y).2+p+5)).2≤_
  cases e:a.1.1 with
  | none =>change a.2+3≤_;unfold crossCost;omega
  | some z =>have H:=signQ_work M d c p hd z y;change a.2+(signQ M d p z y).2+p+5≤_;unfold crossCost;omega
variable [DecidableEq X]
def parentTest (e:ForestMeter.EdgeQ X) (d:NatRead X) (o x y:X) :=
  let a:=e x y;let u:=d y o;let v:=d x o
  (a.1 && decide (u.1+1=v.1),a.2+u.2+v.2+5)
def climbQ (M:Measurements X E B) (e:ForestMeter.EdgeQ X) (d:NatRead X) (p D:ℕ) (xs:List X)
    (o:X) (seams:List E) (seed:B) : ℕ→X→(B×ℕ)×ℕ
  | 0,_ => ((seed,0),1)
  | t+1,x => if x=o then ((seed,0),2) else
      let a:=seekQ (parentTest e d o x) xs;let y:=a.1.1.getD x
      let v:=climbQ M e d p D xs o seams seed t y
      let s:=crossQ M d p D y x v.1.1 seams
      ((s.1.1,a.1.2+v.1.2+s.1.2),a.2+v.2+s.2+7)
theorem climbQ_val (M:Measurements X E B) (e:ForestMeter.EdgeQ X) (d:NatRead X) (p D:ℕ) (xs:List X)
    (o:X) (l:List E) (seed:B) (t:ℕ) (x:X) :
    (climbQ M e d p D xs o l seed t x).1=
      Recovery.climb M (fun a b=>(d a b).1) D (ForestMeter.edgeVal e) xs o l seed t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    by_cases hx:x=o
    · simp [climbQ,Recovery.climb,hx]
    have q:(seekQ (parentTest e d o x) xs).1=Recovery.predecessor (fun a b=>(d a b).1) (ForestMeter.edgeVal e) xs o x:=seekQ_val ..
    simp only [climbQ,Recovery.climb,hx,ite_false,crossQ_val,ih,q]
def tagStep (a c p n l:ℕ) := (1+n*((a+2*c+5)+4))+crossCost c p l+7
theorem climbQ_work (M:Measurements X E B) (e:ForestMeter.EdgeQ X) (d:NatRead X) (a c p D:ℕ)
    (he:∀x y,(e x y).2≤a) (hd:∀x y,(d x y).2≤c) (xs:List X) (o:X) (l:List E) (seed:B) (t:ℕ) (x:X) :
    (climbQ M e d p D xs o l seed t x).2≤2+t*tagStep a c p xs.length l.length := by
  induction t generalizing x with
  | zero =>simp [climbQ]
  | succ t ih =>
    by_cases hx:x=o
    · simp [climbQ,hx]
    let A:=seekQ (parentTest e d o x) xs;let y:=A.1.1.getD x
    let V:=climbQ M e d p D xs o l seed t y
    have H (z:X) : (parentTest e d o x z).2≤a+2*c+5 := by
      have u:=he x z;have v:=hd z o;have w:=hd x o;change (e x z).2+(d z o).2+(d x o).2+5≤_;omega
    have cp:=seekQ_work (parentTest e d o x) xs _ H;have cc:=crossQ_work M d c p D hd y x V.1.1 l
    have cv:=ih y
    change A.2≤1+xs.length*((a+2*c+5)+4) at cp;change V.2≤2+t*tagStep a c p xs.length l.length at cv
    simp only [climbQ,hx,ite_false];change A.2+V.2+(crossQ M d p D y x V.1.1 l).2+7≤_
    rw [Nat.succ_mul];change _≤2+(t*tagStep a c p xs.length l.length+((1+xs.length*((a+2*c+5)+4))+crossCost c p l.length+7))
    omega
#print axioms climbQ_val
#print axioms climbQ_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

