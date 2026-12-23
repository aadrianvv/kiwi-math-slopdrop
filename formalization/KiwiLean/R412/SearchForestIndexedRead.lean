import KiwiLean.R412.SearchForestPegWords
import KiwiLean.R412.ConeResult
/-! Read any of the three physical deck coordinates without comparing a
semantic shape or function. Copy the complete selected tree and every owner
label; traversal and allocation are charged rather than assumed constant. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {X A:Type} {h:ℕ}

def ordinalRead : List A→ℕ→Option A×ℕ
  | [],_ => (none,1)
  | a::_,0 => (some a,2)
  | _::as,i+1 => let q:=ordinalRead as i; (q.1,q.2+3)
theorem ordinalRead_val (as:List A) (i:ℕ) : (ordinalRead as i).1=as[i]? := by
  induction as generalizing i with
  | nil => simp [ordinalRead]
  | cons a as ih => cases i <;> simp [ordinalRead,ih]
theorem ordinalRead_cost (as:List A) (i:ℕ) : (ordinalRead as i).2≤3*i+2 := by
  induction as generalizing i with
  | nil => simp [ordinalRead]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => have H:=ih i; simp only [ordinalRead,Nat.mul_succ]; omega

def copyOwner : List A→List A×ℕ
  | [] => ([],2)
  | a::as => let q:=copyOwner as; (a::q.1,q.2+3)
theorem copyOwner_ok (as:List A) : (copyOwner as).1=as ∧ (copyOwner as).2=3*as.length+2 := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    refine ⟨congrArg (List.cons a) ih.1,?_⟩
    change (copyOwner as).2+3=_; rw [ih.2,List.length_cons,Nat.mul_succ]
def copyTree : Result X→Result X×ℕ
  | .leaf => (.leaf,2)
  | .mark a => let q:=copyTree a; (.mark q.1,q.2+3)
  | .join a b x y => let p:=copyTree a;let q:=copyTree b;(.join p.1 q.1 x y,p.2+q.2+8)
theorem copyTree_ok (a:Result X) : (copyTree a).1=a ∧ (copyTree a).2≤8*a.steps := by
  induction a with
  | leaf => exact ⟨rfl,by change 2≤8*1;decide⟩
  | mark a ih =>
    refine ⟨congrArg Result.mark ih.1,?_⟩
    change (copyTree a).2+3≤8*(a.steps+1);omega
  | join a b x y ih jh =>
    refine ⟨by change Result.join (copyTree a).1 (copyTree b).1 x y=_;rw [ih.1,jh.1],?_⟩
    change (copyTree a).2+(copyTree b).2+8≤8*(a.steps+b.steps+1);omega

abbrev ReadPage (b:Shape h) (X:Type) := List (List (b.Nodes×X)×List (Result (X⊕b.Nodes)))
abbrev Hit (b:Shape h) (X:Type) := List (b.Nodes×X)×Result (X⊕b.Nodes)
def readWinner (b:Shape h) (a:ReadPage b X) (j k:ℕ) : Option (Hit b X)×ℕ :=
  let v:=ordinalRead a j
  match v.1 with
  | none => (none,v.2+2)
  | some (p,trees) =>
    let w:=ordinalRead trees k
    match w.1 with
    | none => (none,v.2+w.2+4)
    | some t =>
      let u:=copyOwner p;let z:=copyTree t
      (some (u.1,z.1),v.2+w.2+u.2+z.2+6)
def lookupForest (d:List (Σb:Shape h,ReadPage b X)) (i j k:ℕ) : Option (Σb:Shape h,Hit b X)×ℕ :=
  let s:=ordinalRead d i
  match s.1 with
  | none => (none,s.2+2)
  | some ⟨b,a⟩ => let w:=readWinner b a j k; (w.1.map (fun v=>⟨b,v⟩),s.2+w.2+3)
def lookupToll (i j k l t:ℕ) := (3*i+2)+(3*j+2)+(3*k+2)+(3*l+2)+8*t+9
theorem literal_indexed_lookup (d:List (Σb:Shape h,ReadPage b X)) (i j k:ℕ) (b:Shape h) (a:ReadPage b X)
    (p:List (b.Nodes×X)) (ts:List (Result (X⊕b.Nodes))) (t:Result (X⊕b.Nodes))
    (hs:d[i]?=some ⟨b,a⟩) (hp:a[j]?=some (p,ts)) (ht:ts[k]?=some t) :
    (lookupForest d i j k).1=some ⟨b,(p,t)⟩ ∧ (lookupForest d i j k).2≤lookupToll i j k p.length t.steps := by
  have s:=(ordinalRead_val d i).trans hs;have v:=(ordinalRead_val a j).trans hp
  have w:=(ordinalRead_val ts k).trans ht;have pc:=copyOwner_ok p;have tc:=copyTree_ok t
  have sc:=ordinalRead_cost d i;have vc:=ordinalRead_cost a j;have wc:=ordinalRead_cost ts k
  constructor
  · simp only [lookupForest,s,readWinner,v,w,Option.map_some,pc.1,tc.1]
  · simp only [lookupForest,s,readWinner,v,w,pc.2,lookupToll];omega
#print axioms literal_indexed_lookup
#print axioms copyTree_ok
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

