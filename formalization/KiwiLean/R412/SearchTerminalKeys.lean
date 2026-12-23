import KiwiLean.R412.SearchTerminalCuts
import KiwiLean.R412.SearchFractionCompareCost
import KiwiLean.R412.RationalLane

/-! Binary keys for the exact lane bins. A huge numerical key consumes
only its binary word: sorting visits actual populated rows, never all
integers between them. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork

def terminalIndex (pos U : Fraction×ℕ) : Word×ℕ :=
  let d:=timesPaid (bitsOf 4,1) U
  let i:=invQ d.1
  let p:=mulQ pos.1 i.1
  let q:=floorQ p.1
  (if q.1.minus then [] else q.1.word,pos.2+d.2+i.2+p.2+q.2+3)

theorem terminalIndex_read (pos U : Fraction×ℕ) :
    value (terminalIndex pos U).1=⌊pos.1.read/(4*U.1.read)⌋₊ := by
  let q:=floorQ (mulQ pos.1 (invQ (timesPaid (bitsOf 4,1) U).1).1).1
  have H := floorQ_read (mulQ_valid pos.1 (invQ (timesPaid (bitsOf 4,1) U).1).1)
  rw [mulQ_read,invQ_read,timesPaid_read,bitsOf_read,←div_eq_mul_inv] at H
  change q.1.read=⌊pos.1.read/(4*U.1.read)⌋ at H
  rw [←Int.floor_toNat,←H]
  change value (if q.1.minus then [] else q.1.word)=q.1.read.toNat
  cases h:q.1.minus <;> simp [Signed.read,h,value]

def wordLT (a b : Word) : Bool×ℕ :=
  let q:=subtract a b
  (q.1.2,q.2+1)
theorem wordLT_read (a b : Word) : (wordLT a b).1=true ↔ value a<value b :=
  (subtract_correct a b).1

def insertKey (a : Word) : List Word→List Word×ℕ
  | []=>([a],1)
  | b::r=>
    let p:=wordLT a b
    let q:=wordLT b a
    if p.1 then (a::b::r,p.2+q.2+2)
    else if q.1 then let t:=insertKey a r;(b::t.1,p.2+q.2+t.2+2)
    else (b::r,p.2+q.2+2)

def insertNatKey (a : ℕ) : List ℕ→List ℕ
  | []=>[a]
  | b::r=>if a<b then a::b::r else if b<a then b::insertNatKey a r else b::r

theorem insertKey_read (a : Word) (r : List Word) :
    (insertKey a r).1.map value=insertNatKey (value a) (r.map value) := by
  induction r with
  | nil=>rfl
  | cons b r ih=>
    simp only [insertKey,insertNatKey,List.map_cons]
    by_cases h:value a<value b
    · simp [h,(wordLT_read a b).mpr h]
    · have h' : (wordLT a b).1=false := by
        cases e:(wordLT a b).1
        · rfl
        · exact (h ((wordLT_read a b).mp e)).elim
      by_cases q:value b<value a
      · simp [h,h',q,(wordLT_read b a).mpr q,ih]
      · have q' : (wordLT b a).1=false := by
          cases e:(wordLT b a).1
          · rfl
          · exact (q ((wordLT_read b a).mp e)).elim
        simp [h,h',q,q']

theorem insertNatKey_mem (a b : ℕ) (r : List ℕ) :
    b∈insertNatKey a r ↔ b=a∨b∈r := by
  induction r with
  | nil=>simp [insertNatKey]
  | cons c r ih=>
    by_cases h:a<c
    · simp [insertNatKey,h]
    · by_cases q:c<a
      · simp [insertNatKey,h,q,ih,or_left_comm]
      · have E:a=c:=by omega
        subst a
        simp [insertNatKey]

theorem insertNatKey_sorted (a : ℕ) (r : List ℕ)
    (h : r.Pairwise (·<·)) : (insertNatKey a r).Pairwise (·<·) := by
  induction r with
  | nil=>simp [insertNatKey]
  | cons c r ih=>
    obtain ⟨H,R⟩:=List.pairwise_cons.mp h
    by_cases ha:a<c
    · rw [insertNatKey,ite_eq_left ha,List.pairwise_cons]
      refine ⟨?_,h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact ha.trans (H b hb)
    · by_cases hc:c<a
      · rw [insertNatKey,ite_eq_right ha,ite_eq_left hc,List.pairwise_cons]
        refine ⟨?_,ih R⟩
        intro b hb
        rcases (insertNatKey_mem a b r).mp hb with rfl|hb
        · exact hc
        · exact H b hb
      · rw [insertNatKey,ite_eq_right ha,ite_eq_right hc]
        exact h

def sortedKeys : List Word→List Word×ℕ
  | []=>([],1)
  | x::xs=>let p:=sortedKeys xs;let q:=insertKey x p.1;(q.1,p.2+q.2+1)

theorem sortedKeys_mem (xs : List Word) (b : ℕ) :
    b∈(sortedKeys xs).1.map value ↔ b∈xs.map value := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [sortedKeys,insertKey_read,insertNatKey_mem,ih]

theorem sortedKeys_sorted (xs : List Word) :
    ((sortedKeys xs).1.map value).Pairwise (·<·) := by
  induction xs with
  | nil=>simp [sortedKeys]
  | cons x xs ih=>simpa [sortedKeys,insertKey_read] using insertNatKey_sorted (value x) _ ih

#print axioms terminalIndex_read
#print axioms sortedKeys_mem
#print axioms sortedKeys_sorted
end KiwiLean.R412.BitWork
