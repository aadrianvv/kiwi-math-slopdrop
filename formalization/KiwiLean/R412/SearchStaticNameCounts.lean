import KiwiLean.R412.SearchStaticRailOrdinal
import KiwiLean.R412.SearchStaticNameCache
import KiwiLean.R412.SearchStaticValidationCore
import KiwiLean.R412.SearchStaticNumericSeeds
import KiwiLean.R412.SearchStaticAxisRadial
import KiwiLean.R412.SearchStaticAxisSites

/-! ## SearchStaticAcceptedCounts -/
section
/-! An actual accepted pre-LP row supplies its computed tag table, never an
assumed oracle table. Its per-edge degree comes from the same raw rail
preprocessing as the accept/reject check; its tree and scale counts are
physically computed from the augmented list length. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
theorem emitted_colour {X:Type} [Fintype X] [DecidableEq X] (b:Shape h) (g:Adj X)
    (xs:List X) (c:b.Clues X) (d:ℕ) (w:b.PreparedRow g xs c d) (hp:b.prepareRow g xs c d=some w) :
    b.colourTable g xs c d=some w.output := by
  cases Q:b.colourTable g xs c d with
  | none=>simp [Shape.prepareRow,Q] at hp
  | some t=>
    by_cases H:b.rowChecks g xs c d (fun x=>(t x).1)
    · simp [Shape.prepareRow,Q,H] at hp
      cases hp;rfl
    · simp [Shape.prepareRow,Q,H] at hp
theorem accepted_tags (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (P:z.2.key.prepareRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val=some w) :
    ∃r t,(Executable.rawNodes z.2.key).head?=some r ∧ (tagCells rows o z).1=some t ∧
      ∀x,(readTagAt z.2.key t (z.2.key.pegTag r) x).1=w.tag x := by
  let b:=z.2.key;let xs:=b.points (List.finRange n)
  have C:=emitted_colour b _ _ _ _ w P
  have K:=tagCells_val rows o z;rw [C] at K
  cases E:(Executable.rawNodes b).head? with
  | none=>simp [Shape.colourTable,E] at C
  | some r=>
    exact ⟨r,xs.map (fun x=>(x,w.output x)),rfl,K,readTagAt_map b xs (b.points_complete List.mem_finRange) (b.pegTag r) w.output⟩
def cardinalSeeds (b:Shape h) (n:ℕ) :=
  let v:=groundPoints b (n+4*h+2) (n,n+1) rfl
  let m:=v.1.length;let tree:=unaryMul m m;let lev:=lastAt (directions h) m
  ((tree.1,tree.2+v.2+m+4),(lev.1+1,lev.2+v.2+m+5))
theorem cardinalSeeds_val (b:Shape h) (n:ℕ) :
    (cardinalSeeds b n).1.1=Shape.PreparedRow.count (b:=b) (X:=Fin n)^2 ∧
    (cardinalSeeds b n).2.1=Shape.PreparedRow.levelCount (b:=b) (X:=Fin n)+1 := by
  have E:(b.points (List.finRange n)).length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=
    listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
  simp only [cardinalSeeds,(unaryMul_val ..).1,groundPoints_val,E,pow_two,lastAt_val,Shape.PreparedRow.levelCount,and_self]
def readNameCounts (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x) : w.NameCounts where
  src:=(n,n+1)
  srcHit:=rfl
  trees:=(cardinalSeeds z.2.key n).1
  treesHit:=(cardinalSeeds_val ..).1
  sites e:=let a:=rowAxis rows o z t base e;(a.1.1+1,a.2+3)
  sitesHit e:=congrArg (·+1) (recordedDegree rows o z w t base tag e)
  levels:=(cardinalSeeds z.2.key n).2
  levelsHit:=(cardinalSeeds_val ..).2
#print axioms emitted_colour
#print axioms accepted_tags
#print axioms readNameCounts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

end

