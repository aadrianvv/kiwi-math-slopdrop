import KiwiLean.R412.SearchForestLabels
import KiwiLean.R412.ConeResult

/-! # The common stored source and forest distance bank
The source matrix and every member's matrix are materialized once in a
finite vector. Distinguish the counted adjacency probes from a full
bit-model bound: decoding a tree adjacency from the recursive result
record is not a unit-time operation. We also bound the work of that
separate decoder by its actual recursive node count below.
-/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestRead
open Stretch.Cone.Run
variable {X : Type*} [DecidableEq X] [Fintype X]

structure Bank (X : Type*) (n : ℕ) where
  source : Store X × ℕ
  trees : Vector (Store X × ℕ) n

def bake {n : ℕ} (g : Adj X) (q : Fin n → Result X) (xs : List X) : Bank X n where
  source := BFSWork.allPairs g xs
  trees := Vector.ofFn fun i => BFSWork.allPairs (q i).test xs

def Bank.effort {n : ℕ} (a : Bank X n) :=
  a.source.2 + ∑ i : Fin n, (a.trees[i.val]).2

theorem all_probes (g : Adj X) (xs : List X) (hn : xs.length=Fintype.card X) :
    (BFSWork.allPairs g xs).2 ≤ 4*(Fintype.card X+2)^6 := by
  have hh := BFSWork.table_work g xs (xs ×ˢ xs) hn
  rw [List.length_product,hn] at hh
  apply hh.trans
  have ha : Fintype.card X ≤ Fintype.card X+2 := by omega
  calc
    _ ≤ ((Fintype.card X+2)*(Fintype.card X+2))*(4*(Fintype.card X+2)^4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ha)
    _ = _ := by ring

theorem bank_probes {n : ℕ} (g : Adj X) (q : Fin n → Result X) (xs : List X)
    (hn : xs.length=Fintype.card X) :
    (bake g q xs).effort ≤ (n+1)*(4*(Fintype.card X+2)^6) := by
  let k := 4*(Fintype.card X+2)^6
  have ht : (∑ i : Fin n, ((bake g q xs).trees[i.val]).2) ≤ ∑ _i : Fin n,k :=
    sum_le_sum (fun i _ => by simpa [bake,k] using all_probes (q i).test xs hn)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  change _+_ ≤ _
  rw [Nat.succ_mul,add_comm]
  exact Nat.add_le_add ht (all_probes g xs hn)

theorem bank_source {n : ℕ} {G : SimpleGraph X} {g : Adj X} (hg : Represents g G)
    (q : Fin n → Result X) (xs : List X) (hx : ∀ x, x ∈ xs) :
    read (bake g q xs).source.1 = G.dist := read_all hg xs hx

theorem bank_ticket {n : ℕ} {G : SimpleGraph X} {g : Adj X} (hg : Represents g G)
    (q : Fin n → Result X) (i : Fin n) (ht : (q i).graph.IsTree)
    (xs : List X) (hx : ∀ x, x ∈ xs) (a w : X) (R : ℕ) :
    ticketSet (bake g q xs).source.1 ((bake g q xs).trees[i.val]).1 xs a w R =
      descendants G (q i).graph a R w := by
  simpa [bake] using ticketSet_actual hg (q i).correct ht xs hx a w R

/-- Count a concrete, deliberately eager recursive walk through a tree result.
The '8' charges at most five vertex comparisons and the Boolean branches
at one join; the counter is not a packed-integer bit-cost model. -/
def testWork (u v : X) : Result X → Bool × ℕ
  | .leaf => (false,1)
  | .mark a =>
    let x := testWork u v a
    (x.1,x.2+1)
  | .join a b y z =>
    let p := testWork u v a
    let q := testWork u v b
    (p.1 || q.1 || decide (((u=y ∧ v=z) ∨ (u=z ∧ v=y)) ∧ u≠v),p.2+q.2+8)

omit [Fintype X] in
theorem testWork_exact (u v : X) (p : Result X) :
    (testWork u v p).1=p.test u v ∧ (testWork u v p).2 ≤ 8*p.steps := by
  induction p with
  | leaf => exact ⟨rfl,by change 1 ≤ 8*1; decide⟩
  | mark a ha =>
    exact ⟨ha.1,by
      change (testWork u v a).2+1 ≤ 8*(a.steps+1)
      rw [Nat.mul_succ]
      omega⟩
  | join a b y z ha hb =>
    constructor
    · simp [testWork,Result.test,ha.1,hb.1]
    change (testWork u v a).2+(testWork u v b).2+8 ≤ 8*(a.steps+b.steps+1)
    rw [Nat.mul_succ,Nat.mul_add]
    omega

#print axioms bank_probes
#print axioms bank_ticket
#print axioms testWork_exact
end KiwiLean.R412.Routing.Diagram.Search.ForestRead
