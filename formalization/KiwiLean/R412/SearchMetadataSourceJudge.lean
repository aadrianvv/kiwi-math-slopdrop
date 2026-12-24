import KiwiLean.R412.SearchMetadataBank
import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchForestRawBits
import KiwiLean.R412.SearchTerminalExamineCost
/-! Paid source distances for the terminal test. Raw adjacency comes from
the one input bit stream, even on nonsymmetric invalid tapes. The BFS bank
is built once; a later pair query pays for scanning the actual saved data. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork
open Routing Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter Stretch.Cone.Run
def judgeGraph (v k:ℕ) (bits:List Bool):=
  let r:=physicalRange v
  let bank:=bakeGraph (tapeProbe bits) (tapeReadCost v) k r.1
  (bank.1,r.2+bank.2+4)
def judgeSource {v:ℕ} (a:ForestRead.Store (Fin v)) (k:ℕ) (x y:Fin v):=distCell a k y x
def prepSourceBill (v k:ℕ):=1+4*v+graphBakeBill v (tapeReadCost v) k+4
def judgeSourceBill (v k:ℕ):=v*v*(2*k+5)+v+3
theorem judgeGraph_spec (v k:ℕ) (bits:List Bool) (bound:bits.length≤v^2):
    let a:=judgeGraph v k bits
    a.2≤(physicalRange v).2+graphBakeBill v (tapeReadCost v) k+4 ∧
    (∀x y:Fin v,(tapeProbe bits x y).2≤tapeReadCost v) ∧
    (∀x y:Fin v,(judgeSource a.1 k x y).1=(BFSWork.distance (flatAdj bits) (List.finRange v) x y).1) ∧
    ∀x y:Fin v,(judgeSource a.1 k x y).1≤v ∧ (judgeSource a.1 k x y).2≤judgeSourceBill v k := by
  let xs:=List.finRange v
  let g:=flatAdj (n:=v) bits
  have E:edgeVal (tapeProbe (n:=v) bits)=g:=funext fun x=>funext fun y=>(tapeProbe_heat bits bound x y).1
  have B:(judgeGraph v k bits).1=(BFSWork.allPairs g xs).1 := by
    change (BFSWork.allPairs (edgeVal (tapeProbe bits)) (physicalRange v).1).1=_
    rw [E,physicalRange_val]
  have F:∀x,x∈xs:=List.mem_finRange
  have Z:∀x y,ForestRead.read (BFSWork.allPairs g xs).1 x y≤v:=fun x y=>by simpa only [Fintype.card_fin] using BFSCell_bound g xs F x y
  have L:(BFSWork.allPairs g xs).1.length=v*v:=by rw [BFSStore_size g xs F];simp [xs]
  refine ⟨?_,fun x y=>(tapeProbe_heat bits bound x y).2,?_,?_⟩
  · have H:=bakeGraph_work (tapeProbe (n:=v) bits) (tapeReadCost v) k (physicalRange v).1
        (by rw [physicalRange_val,List.length_finRange,Fintype.card_fin])
    exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa only [Fintype.card_fin] using H) _) 4
  · intro x y;dsimp only [judgeSource];rw [B,distCell_val,ForestRead.read,BFSWork.allPairs,
      BFSWork.table_value g xs F,ForestRead.fetch_list _ _ (List.mem_product.mpr ⟨F x,F y⟩),BFSWork.distance_value g xs F]
  · intro x y;dsimp only [judgeSource];rw [B]
    refine ⟨Z y x,?_⟩
    have H:=distCell_work (BFSWork.allPairs g xs).1 k v Z y x
    rw [L] at H;exact H
theorem terminalRate_same {n v:ℕ} (src src':Fin v→Fin v→ℕ×ℕ) (dst dst':Fin n→Fin n→ℕ×ℕ)
    (emb:Fin v→Fin n) (S:∀x y,(src x y).1=(src' x y).1) (D:∀x y,(dst x y).1=(dst' x y).1)
    (l:List (Fin v×Fin v)):
    (terminalRate src dst emb l).1=(terminalRate src' dst' emb l).1 := by
  induction l with
  | nil=>rfl
  | cons a r ih=>
    rcases a with ⟨x,y⟩
    have R:(ratioTape (dst (emb x) (emb y)) (src y x)).1=(ratioTape (dst' (emb x) (emb y)) (src' y x)).1:=by
      simp only [ratioTape,intTape,D,S]
    simp only [terminalRate,R,ih,S,D]
#print axioms judgeGraph_spec
#print axioms terminalRate_same
end KiwiLean.R412.BitWork
