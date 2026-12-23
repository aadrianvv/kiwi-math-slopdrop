import KiwiLean.R412.SearchTapePatchWire
import KiwiLean.R412.SearchTapeMarkSeeds

/-! The lower mark of a physical patch is suppressed exactly when its
label contains two different stored colours. Simply taking both extrema
without this test would compute the wrong next clock. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Threshold
variable {X I:Type}

def PatchPorts.sameColour (p:PatchPorts X) (x y:X) :=
  let a:=p.colour x;let b:=p.colour y;let t:=p.eq a.1 b.1;(t.1,a.2+b.2+t.2+3)
def PatchPorts.sampleFlag (p:PatchPorts X) (point:I→X→Bool×ℕ) (i:I) (x:X) :=
  criterion (point i x) (p.inner x)

def PatchPorts.uniformWord (p:PatchPorts X) (point:I→X→Bool×ℕ) (xs:List X) (i:I) :=
  let f:=filterWire (p.sampleFlag point i) xs
  let t:=everyQ (fun x=>everyQ (p.sameColour x) f.1) f.1;(t.1,f.2+t.2+3)

theorem PatchPorts.uniformWord_true [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q)
    (R:Weights I X) (point:I→X→Bool×ℕ) (xs:List X) (all:∀x,x∈xs) (i:I)
    (P:∀x,(point i x).1=true ↔ x∈R.points i) :
    (p.uniformWord point xs i).1=true ↔
      ∀x∈Q.sample R i,∀y∈Q.sample R i,Q.color x=Q.color y := by
  let l:=(filterWire (p.sampleFlag point i) xs).1
  have E (x) : x∈l ↔ x∈Q.sample R i := by
    rw [show l=xs.filter _ from filterWire_eq ..,List.mem_filter,and_iff_right (all x)]
    simp only [PatchPorts.sampleFlag,criterion,Bool.and_eq_true,P,p.inner_true Q H,Table.sample,Finset.mem_inter]
  change (everyQ (fun u=>everyQ (p.sameColour u) l) l).1=true ↔ _
  simp only [everyQ_true,PatchPorts.sameColour,E,H.eq,H.colour]

def patchFlagged (uniform:I→Bool×ℕ) (v:I×MarkRecord) :=
  let u:=uniform v.1
  let d:MarkRecord:=⟨if u.1 then v.2.lo else zeroTape,v.2.hi,v.2.mass⟩
  ((v.1,d),u.2+4)

def PatchPorts.markPage (p:PatchPorts X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ)
    (xs:List X) (z:X) (names:List I) (θ:Fraction) :=
  let a:=markSeeds mass (p.sampleFlag point) (p.ownClock xs θ) xs z names
  let b:=gather (patchFlagged (p.uniformWord point xs)) a.1
  (b.1,a.2+b.2+3)

theorem PatchPorts.markPage_exact [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q)
    (R:Weights I X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (xs:List X) (z:X) (names:List I)
    (θ:Fraction) (v:θ.valid) (all:∀x,x∈xs) (N:names.Nodup) (labels:∀i,i∈names ↔ i∈R.labels)
    (M:∀i∈names,(mass i).1.valid ∧ (mass i).1.read=R.mass i)
    (P:∀i∈names,∀x,(point i x).1=true ↔ x∈R.points i) :
    MarkInputs (p.markPage mass point xs z names θ).1 (Q.marks R z θ.read) := by
  let S:=R.onEdge Q.inside
  let src:=markSeeds mass (p.sampleFlag point) (p.ownClock xs θ) xs z names
  have B:MarkInputs src.1 (S.marking z (Q.own θ.read)) := by
    apply markSeeds_spec S mass (p.sampleFlag point) (p.ownClock xs θ) _ xs z names N labels all M
    · intro i hi x
      simp only [PatchPorts.sampleFlag,criterion,Bool.and_eq_true,P i hi,p.inner_true Q H,S,Weights.onEdge,Finset.mem_inter]
    exact p.ownClock_read Q H xs all θ v
  let f:=patchFlagged (p.uniformWord point xs)
  have read:(p.markPage mass point xs z names θ).1=src.1.map (fun v=>(f v).1):=gather_rows .. 
  have keys:(src.1.map (fun v=>(f v).1)).map Prod.fst=src.1.map Prod.fst := by rw [List.map_map];rfl
  refine ⟨by rw [read,keys];exact B.once,by intro i;rw [read,keys];exact B.labels i,?_⟩
  intro r hr;rw [read,List.mem_map] at hr;obtain ⟨a,ha,rfl⟩:=hr
  have m:a.1∈names:=(labels _).mpr ((B.labels _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
  obtain ⟨valid,lo,hi,ms⟩:=B.records a ha
  have U:=p.uniformWord_true Q H R point xs all a.1 (P _ m)
  let uniform:=∀x∈Q.sample R a.1,∀y∈Q.sample R a.1,Q.color x=Q.color y
  by_cases hu:uniform
  · dsimp only [uniform] at hu
    have ok:=(U.mpr hu)
    simp only [f,patchFlagged,ite_eq_left ok,Table.marks,Table.lower,ite_eq_left hu]
    exact ⟨valid,lo,hi,ms⟩
  dsimp only [uniform] at hu
  have no:=mt U.mp hu
  simp only [f,patchFlagged,ite_eq_right no,Table.marks,Table.lower,ite_eq_right hu]
  exact ⟨⟨zeroTape_ok.2.1,valid.2⟩,zeroTape_ok.1,hi,ms⟩

#print axioms PatchPorts.uniformWord_true
#print axioms PatchPorts.markPage_exact
end KiwiLean.R412.BitWork
