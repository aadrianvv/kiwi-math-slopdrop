import KiwiLean.R412.SearchForestPolynomial

/-! No oracle Fintype is required by the executable entry point. Build the
actual supply of vertices from the user's list, and pay for a full linear
cardinality walk whenever a primitive needs it (including bookkeeping). -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {X:Type} [DecidableEq X]

def carrierArray (xs:List X) := maskList (fun _=>(true,1)) xs
theorem carrierArray_val (xs:List X) : (carrierArray xs).1=xs.toFinset := by
  simp [carrierArray,maskList_value]
theorem carrierArray_work (xs:List X) : (carrierArray xs).2≤xs.length*(1+xs.length+3) :=
  maskList_work _ _ (by intro; rfl) xs
@[instance_reducible] def capturedCarrier (xs:List X) (all:∀x,x∈xs) : Fintype X where
  elems:=(carrierArray xs).1
  complete x:=by rw [carrierArray_val]; exact List.mem_toFinset.mpr (all x)
def forestWithArray (xs:List X) (all:∀x,x∈xs) (e:EdgeQ X) (c:ℕ) (o:X) :=
  let _ := capturedCarrier xs all
  graphForest e c xs o
theorem array_eq [Fintype X] (xs:List X) (all:∀x,x∈xs) (e:EdgeQ X) (c:ℕ) (o:X) :
    forestWithArray xs all e c o=graphForest e c xs o := by
  unfold forestWithArray; rw [show capturedCarrier xs all=(inferInstance:Fintype X) from Subsingleton.elim ..]
def sourceForest (xs:List X) (all:∀x,x∈xs) (rows:List ((X×X)×Bool)) (o:X) :=
  let a:=forestWithArray xs all (rowEdge rows) (4*xs.length^2+1) o
  (a.1,(carrierArray xs).2 + (a.2+5)*(xs.length+2)^2)
theorem no_oracle_forest : ∃K,∀ {X:Type} [DecidableEq X] (xs:List X) (all:∀x,x∈xs)
    (rows:List ((X×X)×Bool)) (o:X) (G:SimpleGraph X), xs.Nodup→2≤xs.length → rows.length≤xs.length^2→
    Represents (edgeVal (rowEdge rows)) G→G.Connected→
    let _ := capturedCarrier xs all
    let a:=sourceForest xs all rows o
    a.1=forest (edgeVal (rowEdge rows)) xs o ∧ a.2≤(xs.length+2)^K := by
  have hn:=VisitGrowth.self (id:ℕ→ℕ)
  have hc:=total_growth hn (((VisitGrowth.const 4).mul (hn.pow 2)).add (VisitGrowth.const 1))
  obtain ⟨K,hK⟩:=(hn.mul (((VisitGrowth.const 1).add hn).add (VisitGrowth.const 3))).add
    ((hc.add (VisitGrowth.const 5)).mul ((hn.add (VisitGrowth.const 2)).pow 2))
  refine ⟨K,?_⟩; intro X _ xs all rows o G hx hn hl H hg
  let _ := capturedCarrier xs all
  have he:xs.length=Fintype.card X:=listing_size xs all hx
  let n:=xs.length; let c:=4*n^2+1
  have hw (x y:X) : (rowEdge rows x y).2≤c := (rowEdge_charge rows x y).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hl) 1)
  have a:=graphForest_work (rowEdge rows) c hw xs all he hx o H hg (he ▸ hn)
  rw [←he] at a
  change _ ∧ _; simp only [sourceForest,array_eq]
  exact ⟨graphForest_val _ _ xs all hx o,(Nat.add_le_add (carrierArray_work xs)
    (Nat.mul_le_mul_right ((n+2)^2) (Nat.add_le_add_right a 5))).trans (hK n)⟩
#print axioms carrierArray_work
#print axioms no_oracle_forest
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

