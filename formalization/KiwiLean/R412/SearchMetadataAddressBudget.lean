import KiwiLean.R412.SearchMetadataAddressScan
import KiwiLean.R412.SearchPrintedCoins
/-! One exponent covers the full numeric address scan in every accepted
row, regardless of the graph or the quality of the row. The comparator
is budgeted at the supplied polynomial wire toll. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Spread Stretch.Cone.Run
theorem metadata_addr_polynomial (h:ℕ) (Q:ℕ→ℕ) (P:Growth id Q) :
    ∃k,∀{X:Type} [Fintype X] [DecidableEq X] {D:ℕ} {b:Shape h} {g:Adj X} {xs:List X} {c:b.Clues X}
      (w:b.PreparedRow g xs c D) (p:b.HostPrint) (hx:∀x,x∈xs) (_o:X) (a:w.Column) (t:ℕ),
      t≤Q (Fintype.card X)→(w.metadataAddress p hx t a).2≤(Fintype.card X+2)^k := by
  let sz:=@Schema.CoinShape.n h
  have C:Growth sz Schema.CoinShape.m:=((Schema.dimensions_polynomial (4*h+1)).1.pull sz).mono Schema.CoinShape.columns
  have Z:Growth sz (fun a=>Q a.n):=P.pull sz
  obtain ⟨k,K⟩:=((Growth.const 1).add (C.mul (Z.add (Growth.const 4)))).add (Growth.const 3)
  refine ⟨k,?_⟩
  intro X _ _ D b g xs c w p hx o a t T
  have B:=(w.metadataAddress_spec p hx t a).2
  have M:w.numCols*(t+4)≤w.numCols*(Q (Fintype.card X)+4):=Nat.mul_le_mul_left _ (Nat.add_le_add_right T 4)
  exact B.trans ((Nat.add_le_add_right (Nat.add_le_add_left M 1) 3).trans (K (w.coinShape o)))
#print axioms metadata_addr_polynomial
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
