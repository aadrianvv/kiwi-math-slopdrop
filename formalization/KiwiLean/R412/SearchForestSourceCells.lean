import KiwiLean.R412.SearchForestRoundCore
/-! Unroll the source adjacency matrix into the input records used by every
candidate, in a single charged scan. The materialized rows recover the
literal original Boolean function, not just its SimpleGraph isomorphism type. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {X:Type}
def writeCells (e:EdgeQ X) : List (X×X)→List ((X×X)×Bool)×ℕ
  | [] => ([],1)
  | p::ps => let b:=e p.1 p.2; let t:=writeCells e ps; ((p,b.1)::t.1,b.2+t.2+4)
theorem writeCells_val (e:EdgeQ X) (ps:List (X×X)) :
    (writeCells e ps).1=ps.map (fun p=>(p,(e p.1 p.2).1)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [writeCells,ih,List.map_cons]
theorem writeCells_work (e:EdgeQ X) (c:ℕ) (h:∀x y,(e x y).2≤c) (ps:List (X×X)) :
    (writeCells e ps).2≤ps.length*(c+4)+1 := by
  induction ps with
  | nil => simp [writeCells]
  | cons p ps ih =>
    have H:=h p.1 p.2; change (e p.1 p.2).2+(writeCells e ps).2+4≤_
    rw [List.length_cons,Nat.succ_mul ps.length]; omega
variable [DecidableEq X]
theorem readCells_actual (e:EdgeQ X) (ps:List (X×X)) (x y:X) (h:(x,y)∈ps) :
    (rowEdge (writeCells e ps).1 x y).1=(e x y).1 := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    by_cases H:p=(x,y)
    · subst p; simp [writeCells,rowEdge]
    have hh:=ih ((List.mem_cons.mp h).resolve_left (Ne.symm H))
    simp [writeCells,rowEdge,H,hh]
def matrixCells (e:EdgeQ X) (xs:List X) :=
  let p:=pairRows xs xs; let a:=writeCells e p.1
  (a.1,p.2+a.2+2)
theorem matrixCells_eq (g:Stretch.Cone.Run.Adj X) (xs:List X) (hv:∀u,u∈xs) :
    edgeVal (rowEdge (matrixCells (sourceEdge g) xs).1)=g := by
  funext x y
  apply readCells_actual (sourceEdge g) (pairRows xs xs).1 x y
  rw [pairRows_val]; exact List.mem_product.mpr ⟨hv x,hv y⟩
omit [DecidableEq X] in
theorem matrixCells_count (e:EdgeQ X) (xs:List X) : (matrixCells e xs).1.length=xs.length^2 := by
  simp only [matrixCells,writeCells_val,List.length_map,pairRows_val,List.length_product,pow_two]
omit [DecidableEq X] in
theorem matrixCells_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X) :
    (matrixCells e xs).2≤arcEntryCost xs.length c := by
  have P:=pairRows_work xs xs; have W:=writeCells_work e c he (pairRows xs xs).1
  have l:(pairRows xs xs).1.length=xs.length*xs.length := by rw [pairRows_val,List.length_product]
  rw [l] at W; change (pairRows xs xs).2+(writeCells e (pairRows xs xs).1).2+2≤_
  unfold arcEntryCost; nlinarith [Nat.zero_le (xs.length^2*c),Nat.zero_le (xs.length*c),Nat.zero_le (xs.length^2)]
#print axioms matrixCells_eq
#print axioms matrixCells_count
#print axioms matrixCells_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
