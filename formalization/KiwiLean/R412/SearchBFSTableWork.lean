import KiwiLean.R412.SearchBFSWork

/-! # The entire materialized source-graph distance table
Run the verified finite-list evaluator on every ordered pair of the listing.
The output table is an actual list, not a repeatedly evaluated function.
For a duplicate-free complete input of size N, even this deliberately naive
implementation makes at most 4(N+2)^6 counted primitive operations. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.BFSWork
open Stretch.Cone.Run
variable {X : Type*} [DecidableEq X] [Fintype X]

def table (g : Adj X) (xs : List X) : List (X × X) → List ((X × X) × ℕ) × ℕ
  | [] => ([],0)
  | j::js =>
    let d := distance g xs j.1 j.2
    let tail := table g xs js
    ((j,d.1)::tail.1,d.2+1+tail.2)

theorem table_value (g : Adj X) (xs : List X) (hx : ∀ x, x ∈ xs) (js : List (X×X)) :
    (table g xs js).1 = js.map (fun j => (j,rank g j.1 j.2)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [table,List.map_cons,distance_value g xs hx,ih]

theorem table_work (g : Adj X) (xs : List X) (js : List (X×X)) (hn : xs.length=Fintype.card X) :
    (table g xs js).2 ≤ js.length*(4*(Fintype.card X+2)^4) := by
  have hc (x y : X) : (distance g xs x y).2+1 ≤ 4*(Fintype.card X+2)^4 := by
    have hh := distance_work g xs x y
    rw [hn] at hh
    unfold hitUnit layerUnit at hh
    nlinarith [Nat.zero_le (Fintype.card X^3),Nat.zero_le (Fintype.card X^2),
      Nat.zero_le (Fintype.card X^4)]
  induction js with
  | nil => simp [table]
  | cons j js ih =>
    change (distance g xs j.1 j.2).2+1+(table g xs js).2 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (hc _ _) ih).trans_eq (Nat.add_comm _ _)

def allPairs (g : Adj X) (xs : List X) := table g xs (xs ×ˢ xs)

theorem complete_table {G : SimpleGraph X} {g : Adj X} (hg : Represents g G) (xs : List X)
    (hx : ∀ x, x ∈ xs) (hn : xs.length=Fintype.card X) :
    (∀ x y, ((x,y),G.dist y x) ∈ (allPairs g xs).1) ∧
      (allPairs g xs).1.length = (Fintype.card X)^2 ∧
      (allPairs g xs).2 ≤ 4*(Fintype.card X+2)^6 := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [allPairs,table_value g xs hx]
    exact List.mem_map.mpr ⟨(x,y),List.mem_product.mpr ⟨hx x,hx y⟩,
      by rw [hg.dist_eq]⟩
  · rw [allPairs,table_value g xs hx,List.length_map,List.length_product,hn,pow_two]
  · have hh := table_work g xs (xs ×ˢ xs) hn
    rw [List.length_product,hn] at hh
    apply hh.trans
    have ha : Fintype.card X ≤ Fintype.card X+2 := by omega
    calc
      _ ≤ ((Fintype.card X+2)*(Fintype.card X+2))*(4*(Fintype.card X+2)^4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ha)
      _ = _ := by ring

#print axioms complete_table
end KiwiLean.R412.Routing.Diagram.Search.BFSWork
