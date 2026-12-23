import KiwiLean.R412.SearchTapeArray

/-! Explicit Boolean quantifier loops on an ordered finite tape. Cardinality
of an image is computed by counting *output labels occurring*, rather
than enumerating subsets of that tape. The pointwise bit bills include
the actual supplied data lookups and boolean comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {α β : Type}

def everyQ (f : α→Bool×ℕ) : List α→Bool×ℕ
  | []=>(true,1)
  | a::r=>let v:=f a; let t:=everyQ f r; (v.1&&t.1,v.2+t.2+3)
def anyQ (f : α→Bool×ℕ) : List α→Bool×ℕ
  | []=>(false,1)
  | a::r=>let v:=f a; let t:=anyQ f r; (v.1||t.1,v.2+t.2+3)
def howMany (f : α→Bool×ℕ) : List α→List Unit×ℕ
  | []=>([],1)
  | a::r=>let v:=f a; let t:=howMany f r; (if v.1 then ()::t.1 else t.1,v.2+t.2+3)

theorem everyQ_true (f : α→Bool×ℕ) (l : List α) :
    (everyQ f l).1=true ↔ ∀x∈l,(f x).1=true := by induction l <;> simp_all [everyQ]
theorem anyQ_true (f : α→Bool×ℕ) (l : List α) :
    (anyQ f l).1=true ↔ ∃x∈l,(f x).1=true := by induction l <;> simp_all [anyQ]

theorem many_length (f : α→Bool×ℕ) (l : List α) :
    (howMany f l).1.length=(l.filter (fun x=>(f x).1)).length := by
  induction l with
  | nil=>rfl
  | cons a t ih=>cases h:(f a).1 <;> simp [howMany,h,ih]

theorem finiteQ_charge (f : α→Bool×ℕ) (l : List α) (K : ℕ) (hh : ∀j∈l,(f j).2≤K) :
    let b:=1+l.length*(K+3)
    (everyQ f l).2≤b ∧ (anyQ f l).2≤b ∧ (howMany f l).2≤b := by
  induction l with
  | nil=>simp [everyQ,anyQ,howMany]
  | cons x r ih=>
    have H:=hh x (List.mem_cons_self ..)
    obtain ⟨A,B,C⟩:=ih (fun j e=>hh j (List.mem_cons_of_mem _ e))
    simp only [everyQ,anyQ,howMany,List.length_cons,Nat.succ_mul]
    exact ⟨by omega,by omega,by omega⟩

def imageMarks (passed : α→Bool×ℕ) (matchLabel : α→β→Bool×ℕ) (xs : List α) (bs : List β) :=
  howMany (fun b=>anyQ (fun a=>let u:=passed a; let q:=matchLabel a b; (u.1&&q.1,u.2+q.2+3)) xs) bs

theorem imageMarks_exact [Fintype α] [Fintype β] [DecidableEq β]
    (passed : α→Bool×ℕ) (matchLabel : α→β→Bool×ℕ) (xs : List α) (bs : List β)
    (full : ∀x,x∈xs) (fullB : ∀b,b∈bs) (nb : bs.Nodup) (c : α→β)
    (code : ∀a b,(matchLabel a b).1=true ↔ c a=b) :
    (imageMarks passed matchLabel xs bs).1.length=
      ((Finset.univ.filter (fun a=>(passed a).1=true)).image c).card := by
  classical
  let f (b : β):=anyQ (fun a=>let u:=passed a; let q:=matchLabel a b; (u.1&&q.1,u.2+q.2+3)) xs
  change (howMany f bs).1.length=_
  rw [many_length,←List.toFinset_card_of_nodup (nb.filter _)]
  congr 1
  ext b
  simp only [List.mem_toFinset,List.mem_filter,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [show (f b).1=true ↔ ∃a,(passed a).1=true ∧ c a=b by
    simp [f,anyQ_true,full,code]]; simp [fullB]

theorem imageMarks_work (passed : α→Bool×ℕ) (matchLabel : α→β→Bool×ℕ) (xs : List α) (bs : List β)
    (p e : ℕ) (P : ∀a∈xs,(passed a).2≤p) (E : ∀a∈xs,∀b∈bs,(matchLabel a b).2≤e) :
    (imageMarks passed matchLabel xs bs).2≤1+bs.length*((1+xs.length*(p+e+6))+3) := by
  apply (finiteQ_charge _ _ (1+xs.length*(p+e+6)) _).2.2
  intro b hb
  exact (finiteQ_charge _ _ (p+e+3) (fun a ha=>Nat.add_le_add_right (Nat.add_le_add (P a ha) (E a ha b hb)) 3)).2.1

#print axioms imageMarks_exact
#print axioms imageMarks_work
end KiwiLean.R412.BitWork
