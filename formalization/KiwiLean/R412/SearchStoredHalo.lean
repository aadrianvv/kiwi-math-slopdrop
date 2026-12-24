import KiwiLean.R412.SearchForestBank
import KiwiLean.R412.SearchCalibratedTrace

/-! Two genuine stored BFS passes implement every halo table even for a false
row and an asymmetric Boolean input. First the unmasked table is built,
then a finite scan materializes the radius-neighbourhood, and only then
is the table for the restricted graph built. The cost charges the inner list
scans in a linear-search table and membership tests on every edge inspection. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.StoredHalo
open Stretch.Cone.Run
variable {X : Type*} [DecidableEq X] [Fintype X]

def near (db : ForestRead.Store X) (C : Finset X) (r : ℕ) (as : List X) (x : X) :=
  Recovery.seek (fun a => decide (a ∈ C ∧ (ForestRead.fetch (a,x) db).1 ≤ r)) as

def shell (db : ForestRead.Store X) (C : Finset X) (r : ℕ) (xs : List X) :=
  (xs.filter (fun x => (near db C r xs x).1.isSome)).toFinset

def make (g : Adj X) (xs : List X) (C : Finset X) (r : ℕ) :=
  let db := BFSWork.allPairs g xs
  let Q := shell db.1 C r xs
  let masked :=  BFSWork.allPairs (restrict g Q) xs
  let scan := (xs.map (fun x => (near db.1 C r xs x).2*(C.card+db.1.length+4)+xs.length+2)).sum
  (masked.1,db.2+scan+masked.2*(2*Q.card+3))

theorem near_spec (g : Adj X) (xs : List X) (hx : ∀ x,x ∈ xs) (C : Finset X) (r : ℕ) (x : X) :
    (near (BFSWork.allPairs g xs).1 C r xs x).1.isSome=true ↔ ∃ a ∈ C,rank g a x ≤ r := by
  have fetch (a : X) : (ForestRead.fetch (a,x) (BFSWork.allPairs g xs).1).1=rank g a x := by
    rw [BFSWork.allPairs,BFSWork.table_value g xs hx]
    exact ForestRead.fetch_list _ _ (List.mem_product.mpr ⟨hx a,hx x⟩)
  simp only [near,Recovery.seek_value,List.isSome_find?,List.any_eq_true,decide_eq_true_iff,fetch,hx,true_and]

theorem shell_eq (g : Adj X) (xs : List X) (hx : ∀ x,x ∈ xs) (C : Finset X) (r : ℕ) :
    shell (BFSWork.allPairs g xs).1 C r xs=neighborhood g C r := by
  ext x
  simp only [shell,List.mem_toFinset,List.mem_filter,hx,true_and,near_spec g xs hx,neighborhood,mem_filter,mem_univ]

theorem make_read (g : Adj X) (xs : List X) (hx : ∀ x,x ∈ xs) (C : Finset X) (r : ℕ) (y x : X) :
    (ForestRead.fetch (y,x) (make g xs C r).1).1=rank (haloGraph g C r) y x := by
  change (ForestRead.fetch (y,x) (BFSWork.allPairs (restrict g (shell (BFSWork.allPairs g xs).1 C r xs)) xs).1).1=_
  rw [shell_eq g xs hx,BFSWork.allPairs,BFSWork.table_value _ xs hx]
  exact ForestRead.fetch_list _ _ (List.mem_product.mpr ⟨hx y,hx x⟩)

def atPoint (C : Finset X) (a : X) (db : ForestRead.Store X) (x y : X) :=
  (ForestRead.fetch (if y ∈ C then y else a,if x ∈ C then x else a) db).1

theorem atPoint_eq (g : Adj X) (xs : List X) (hx : ∀ x,x ∈ xs) (C : Finset X) (r : ℕ) (a x y : X) :
    atPoint C a (make g xs C r).1 x y=haloTable g C r a x y := make_read g xs hx C r _ _

private theorem total_le {A : Type*} (f : A → ℕ) (u : ℕ) (b : ∀ x,f x ≤ u) (l : List A) :
    (l.map f).sum ≤ l.length*u := by
  induction l with
  | nil => simp
  | cons a t ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (b a) ih

def bill (n : ℕ) :=
  let p := 4*(n+2)^6
  p + n*(n*(n+n^2+4)+n+2) + p*(2*n+3)

theorem charge (g : Adj X) (xs : List X) (hx : xs.length=Fintype.card X) (C : Finset X) (r : ℕ) :
    (make g xs C r).2 ≤ bill (Fintype.card X) := by
  let n := Fintype.card X
  let db := BFSWork.allPairs g xs
  let Q := shell db.1 C r xs
  let f := fun x => (near db.1 C r xs x).2*(C.card+db.1.length+4)+xs.length+2
  have cells : db.1.length ≤ n^2 := by
    have hl (js : List (X×X)) : (BFSWork.table g xs js).1.length=js.length := by
      induction js with
      | nil => rfl
      | cons a t ih => simpa only [BFSWork.table,List.length_cons] using congrArg (·+1) ih
    exact (hl _).le.trans_eq (by rw [List.length_product,hx,pow_two])
  have cost : ∀ x,f x ≤ n*(n+n^2+4)+n+2 := by
    intro x
    have q : (near db.1 C r xs x).2 ≤ n := (Recovery.seek_bound ..).trans_eq hx
    have c := Finset.card_le_univ C
    dsimp only [f]
    rw [hx]
    gcongr
  have sum := total_le f _ cost xs
  rw [hx] at sum
  have h₁ := ForestRead.all_probes g xs hx
  have h₂ := ForestRead.all_probes (restrict g Q) xs hx
  have hc : Q.card ≤ n := Finset.card_le_univ _
  change db.2+(xs.map f).sum+(BFSWork.allPairs (restrict g Q) xs).2*(2*Q.card+3) ≤ _
  unfold bill
  exact Nat.add_le_add (Nat.add_le_add h₁ sum) (Nat.mul_le_mul h₂ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _))

#print axioms atPoint_eq
#print axioms charge
end KiwiLean.R412.Routing.Diagram.Search.StoredHalo
