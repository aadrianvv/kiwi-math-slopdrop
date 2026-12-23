import KiwiLean.R412.SearchStaticLPEmit
import KiwiLean.R412.SearchStaticWireBridge
/-! Genuine word-for-word allocation of the raw LP table consumed by the
dynamic solver. No coordinates are reordered or normalized here. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter
def cloneWord : Word→Word×ℕ
  | []=>([],1)
  | b::w=>let a:=cloneWord w;(b::a.1,a.2+3)
theorem cloneWord_val (w:Word) : (cloneWord w).1=w ∧ (cloneWord w).2=3*w.length+1 := by
  induction w with
  | nil=>simp [cloneWord]
  | cons a w ih=>
    constructor
    · exact congrArg (List.cons a) ih.1
    · change (cloneWord w).2+3=3*(w.length+1)+1
      rw [ih.2,Nat.mul_add]
def copyQ (q:WireQ) : Fraction×ℕ :=
  let a:=cloneWord q.top.word;let b:=cloneWord q.den
  (⟨⟨q.top.minus,a.1⟩,b.1⟩,a.2+b.2+4)
theorem copyQ_val (q:WireQ) : (copyQ q).1=q.fraction := by
  simp only [copyQ,(cloneWord_val ..).1];rfl
theorem copyQ_work (q:WireQ) : (copyQ q).2≤6*q.fraction.width+6 := by
  simp only [copyQ,(cloneWord_val ..).2];change _≤6*max q.top.word.length q.den.length+6
  have P:=le_max_left q.top.word.length q.den.length;have Q:=le_max_right q.top.word.length q.den.length;omega
variable {m:ℕ} {I:Type}
abbrev RawPair:=Fraction×List Fraction
def copyLine (q:WireLine m) : RawPair×ℕ :=
  let r:=copyQ q.rhs;let v:=wholeList (fun z:Fin m×WireQ=>copyQ z.2) q.coefs
  let c:=mapRecords Prod.snd v.1
  ((r.1,c.1),r.2+v.2+c.2+4)
theorem copyLine_val (q:WireLine m) :
    (copyLine q).1=(q.rhs.fraction,q.coefs.map (fun p=>p.2.fraction)) := by
  simp only [copyLine,copyQ_val,mapRecords_val,wholeList_val,List.map_map];rfl
def rawLineCost (k w:ℕ) := (6*w+6)+(1+k*(6*w+6+4))+(4*k+1)+4
theorem copyLine_work (q:WireLine m) (k w:ℕ) (H:q.coefs.length≤k) (v:q.rhs.fraction.width≤w)
    (V:∀a∈q.coefs,a.2.fraction.width≤w) : (copyLine q).2≤rawLineCost k w := by
  have A:=(copyQ_work q.rhs).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 v) _)
  have B:=wholeList_work (fun z:Fin m×WireQ=>copyQ z.2) q.coefs (6*w+6) (fun z hz=>
    (copyQ_work z.2).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (V z hz)) _))
  simp only [copyLine,mapRecords_cost,wholeList_val,List.length_map,rawLineCost]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A (B.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ H) _)))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 H) _)) _
def rawOccurrences (q:List (I×WireLine m)) :=
  let t:=wholeList (fun p:I×WireLine m=>copyLine p.2) q;let v:=mapRecords Prod.snd t.1
  (v.1,t.2+v.2+3)
theorem rawOccurrences_val (q:List (I×WireLine m)) :
    (rawOccurrences q).1=q.map (fun p=>(p.2.rhs.fraction,p.2.coefs.map (fun z=>z.2.fraction))) := by
  simp only [rawOccurrences,wholeList_val,mapRecords_val,List.map_map,copyLine_val];rfl
theorem rawOccurrences_work (q:List (I×WireLine m)) (k w:ℕ)
    (H:∀p∈q,p.2.coefs.length≤k ∧ p.2.rhs.fraction.width≤w ∧ ∀a∈p.2.coefs,a.2.fraction.width≤w) :
    (rawOccurrences q).2≤1+q.length*(rawLineCost k w+4)+(4*q.length+1)+3 := by
  have V:=wholeList_work (fun p:I×WireLine m=>copyLine p.2) q _ (fun p hp=>copyLine_work p.2 k w
    (H p hp).1 (H p hp).2.1 (H p hp).2.2)
  simp only [rawOccurrences,mapRecords_cost,wholeList_val,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add_right V _) _
#print axioms rawOccurrences_val
#print axioms rawOccurrences_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
