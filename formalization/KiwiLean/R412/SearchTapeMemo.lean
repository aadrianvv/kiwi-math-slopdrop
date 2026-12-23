import KiwiLean.R412.SearchTapeArray

/-! Indexed table reads implemented by a scan of stored keys and already
materialized values. The finite callback builds once per row; reading
does not rerun it. Duplicates are permitted when they hold the same value. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {α β : Type}

def firstCell (eq : α→α→Bool×ℕ) (d : β) (i : α) : List (α×β)→β×ℕ
  | []=>(d,1)
  | (a,v)::t=>let c:=eq a i
               if c.1 then (v,c.2+2) else let z:=firstCell eq d i t; (z.1,c.2+z.2+3)

def tabKeys (f : α→β×ℕ) (l : List α) := gather (fun a=>let v:=f a; ((a,v.1),v.2+2)) l

theorem tabKeys_keys (f : α→β×ℕ) (l : List α) : (tabKeys f l).1.map Prod.fst=l := by
  simp [tabKeys,gather_rows,List.map_map,Function.comp_def]

theorem tabKeys_cost (f : α→β×ℕ) (l : List α) (K : ℕ) (h : ∀j∈l,(f j).2≤K) :
    (tabKeys f l).2≤1+l.length*(K+5) := gather_cost _ _ (K+2) (fun j e=>Nat.add_le_add_right (h j e) 2)

theorem firstCell_valid (eq : α→α→Bool×ℕ) (e : ∀u v,(eq u v).1=true ↔ u=v)
    (d : β) (f : α→β) (l : List (α×β)) (h : ∀p∈l,p.2=f p.1) (i : α) (hi : i∈l.map Prod.fst) :
    (firstCell eq d i l).1=f i := by
  induction l with
  | nil=>simp at hi
  | cons p l ih=>
    rcases p with ⟨a,v⟩
    rw [firstCell]; dsimp only
    by_cases q:(eq a i).1=true
    · rw [ite_eq_left q]; exact (h _ (List.mem_cons_self ..)).trans (congrArg f ((e ..).mp q))
    rw [ite_eq_right q]; apply ih (fun p e=>h p (List.mem_cons_of_mem _ e))
    exact (List.mem_cons.mp hi).resolve_left (fun h=>q ((e ..).mpr h.symm))

theorem firstCell_printed (eq : α→α→Bool×ℕ) (e : ∀u v,(eq u v).1=true ↔ u=v)
    (d : β) (f : α→β×ℕ) (l : List α) (i : α) (hi : i∈l) :
    (firstCell eq d i (tabKeys f l).1).1=(f i).1 := by
  apply firstCell_valid eq e d (fun i=>(f i).1) _ _ _ ((tabKeys_keys f l).symm ▸ hi)
  intro p hp
  rw [tabKeys,gather_rows,List.mem_map] at hp; obtain ⟨a,_,rfl⟩:=hp; rfl

theorem firstCell_cost (eq : α→α→Bool×ℕ) (K : ℕ) (h : ∀u v,(eq u v).2≤K) (d : β) (i : α)
    (l : List (α×β)) : (firstCell eq d i l).2≤1+l.length*(K+3) := by
  induction l with
  | nil=>simp [firstCell]
  | cons p t ih=>
    rcases p with ⟨a,v⟩; rw [firstCell,List.length_cons,Nat.succ_mul]; dsimp only
    have H:=h a i
    split <;> omega

def bothKeys {γ : Type} (eq : α→α→Bool×ℕ) (e : γ→γ→Bool×ℕ) (a b : α×γ) :=
  let t:=eq a.1 b.1; let v:=e a.2 b.2; (t.1&&v.1,t.2+v.2+3)

theorem bothKeys_eq {γ : Type} (eq : α→α→Bool×ℕ) (e : γ→γ→Bool×ℕ)
    (h : ∀u v,(eq u v).1=true ↔ u=v) (k : ∀u v,(e u v).1=true ↔ u=v) (a b : α×γ) :
    (bothKeys eq e a b).1=true ↔ a=b := by simp [bothKeys,h,k,Prod.ext_iff]

#print axioms firstCell_printed
#print axioms firstCell_cost
end KiwiLean.R412.BitWork
