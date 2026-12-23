import KiwiLean.R412.SearchTapePathPick
/-! Stored Bellman recurrence for one target vertex. All paths in a
row have at most the current depth, also on false input arrays with
negative weights or missing direct links. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {V : Type} {m : ℕ}

def appendLinks (tail : List (Fin m)) : List (Fin m)→List (List (Fin m))×ℕ
  | [] => ([],1)
  | j::r => let v:=appendLinks tail r; ((j::tail)::v.1,v.2+3)

theorem appendLinks_spec (p a : List (Fin m)) :
    (appendLinks p a).1=a.map (·::p) ∧ (appendLinks p a).2=1+3*a.length := by
  induction a with
  | nil => simp [appendLinks]
  | cons j a ih =>
    refine ⟨congrArg (List.cons (j::p)) ih.1,?_⟩
    change (appendLinks p a).2+3=1+3*(a.length+1)
    rw [ih.2];omega

def optionsMeter (links : V→V→List (Fin m)×ℕ) (u : V) :
    Bellman.Table V m→List (List (Fin m))×ℕ
  | [] => ([],1)
  | (v,r)::l => let p:=links u v; let a:=appendLinks r p.1; let t:=optionsMeter links u l
                  (a.1++t.1,p.2+a.2+t.2+2*a.1.length+4)

theorem optionsMeter_value (links : V→V→List (Fin m)×ℕ) (u : V) (t : Bellman.Table V m) :
    (optionsMeter links u t).1=Bellman.options (fun i j=>(links i j).1) u t := by
  induction t with
  | nil => rfl
  | cons p l ih => rcases p with ⟨v,r⟩; simp [optionsMeter,appendLinks_spec,ih,Bellman.options]

theorem optionsMeter_work (links : V→V→List (Fin m)×ℕ) (u : V) (t : Bellman.Table V m)
    (L C : ℕ) (lk : ∀u v,(links u v).1.length≤L ∧ (links u v).2≤C) :
    (optionsMeter links u t).2≤1+t.length*(C+5*L+5) := by
  induction t with
  | nil => simp [optionsMeter]
  | cons p l ih =>
    rcases p with ⟨v,r⟩; have h:=lk u v
    rw [optionsMeter,List.length_cons,Nat.succ_mul l.length (C+5*L+5)]
    rw [(appendLinks_spec r _).1,(appendLinks_spec r _).2,List.length_map]; omega

def lineMeter (eq : V→V→Bool×ℕ) (links : V→V→List (Fin m)×ℕ) (direct : V→V→Fin m×ℕ)
    (x : TapeRow m) (u v : V) (old : Bellman.Table V m) :=
  let e:=eq u v;let d:=direct u v; let z:=optionsMeter links u old
  let p:=pathSelect x (if e.1 then [] else [d.1]) z.1
  (p.1.1,e.2+z.2+d.2+p.2+6)

theorem lineMeter_value [DecidableEq V] (eq : V→V→Bool×ℕ) (E : ∀u v,(eq u v).1=true ↔ u=v) (links : V→V→List (Fin m)×ℕ) (direct : V→V→Fin m×ℕ)
    (x : TapeRow m) (ok : x.ok) (u v : V) (old : Bellman.Table V m) :
    (lineMeter eq links direct x u v old).1=Bellman.line (fun a b=>(links a b).1) (fun a b=>(direct a b).1)
      x.point u v old := by
  change (pathSelect x _ _).1.1=_
  rw [(pathSelect_spec x ok _ _).1,optionsMeter_value]
  unfold Bellman.line
  by_cases h:u=v
  · rw [ite_eq_left ((E u v).mpr h),ite_eq_left h]
  rw [ite_eq_right (mt (E u v).mp h),ite_eq_right h]

def vertexTable (eq : V→V→Bool×ℕ) (links : V→V→List (Fin m)×ℕ) (direct : V→V→Fin m×ℕ)
    (x : TapeRow m) (order : List V) (v : V) : ℕ→Bellman.Table V m×ℕ
  | 0 => ([(v,[])],2)
  | k+1 => let t:=vertexTable eq links direct x order v k
           let z:=gather (fun u=>let p:=lineMeter eq links direct x u v t.1; ((u,p.1),p.2+2)) order
           (z.1,t.2+z.2+3)

theorem vertexTable_value [DecidableEq V] (eq : V→V→Bool×ℕ) (E : ∀u v,(eq u v).1=true ↔ u=v) (links : V→V→List (Fin m)×ℕ) (direct : V→V→Fin m×ℕ)
    (x : TapeRow m) (ok : x.ok) (order : List V) (v : V) (k : ℕ) :
    (vertexTable eq links direct x order v k).1=Bellman.table (fun a b=>(links a b).1)
      (fun a b=>(direct a b).1) x.point order v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [vertexTable,gather_rows,Bellman.table,lineMeter_value eq E _ _ _ ok,ih]

theorem all_path_lengths [DecidableEq V] (links : V→V→List (Fin m)) (direct : V→V→Fin m)
    (x : Point m) (order : List V) (v : V) (k : ℕ) :
    ∀ p∈Bellman.table links direct x order v k,p.2.length≤k := by
  induction k with
  | zero => simp [Bellman.table]
  | succ k ih =>
    intro p hp; rw [Bellman.table,List.mem_map] at hp
    obtain ⟨u,_,rfl⟩:=hp
    have H := (Bellman.pick_spec x (if u=v then [] else [direct u v]) (Bellman.options links u (Bellman.table links direct x order v k))).1
    rw [List.mem_cons] at H
    rcases H with h|h
    · change (Bellman.pick _ _ _).length≤k+1; rw [h]; split <;> simp
    rw [Bellman.mem_options] at h
    obtain ⟨z,r,j,hr,_,eq⟩:=h
    change (Bellman.pick _ _ _).length≤k+1
    rw [eq,List.length_cons]; exact Nat.succ_le_succ (ih (z,r) hr)

#print axioms optionsMeter_work
#print axioms vertexTable_value
#print axioms all_path_lengths
end KiwiLean.R412.BitWork
