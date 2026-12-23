import KiwiLean.R412.SearchAllRowBits
import KiwiLean.R412.SearchPrintedLP
import KiwiLean.R412.SearchStaticSourceBudgets

/-! Recover the original box and bounded-bit facts for each concrete
printed LP, including infeasible guesses, from source representation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)

attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.rowSteps Shape.ruledAt Shape.siteAt
private theorem sendBox {Y:Type} {m:ℕ} {a b:System Y m} (e:a=b) (ok:b.box):a.box:=e.symm ▸ ok
private theorem sendBits {Y:Type} {m s t:ℕ} {a b:System Y m} (e:a=b) (j:s=t) (ok:b.bits t):a.bits s:=e.symm ▸ j.symm ▸ ok
theorem true_system :
    (C).problem.box ∧ (C).problem.bits (C).bits ∧ (∀j,j∈(C).order) ∧ 0<(C).m:=by
  let : Nonempty (Shape.PreparedRow.TreeId (b:=a.z.2.key) (X:=Fin a.n)):=
    ⟨⟨0,Nat.pow_pos (Shape.PreparedRow.nonzero (b:=a.z.2.key) a.o)⟩⟩
  let t:=a.w.listing a.z.2.key.standardPrint List.mem_finRange
  have n:2≤Shape.PreparedRow.count (b:=a.z.2.key) (X:=Fin a.n):=a.size_m ▸ a.two.trans a.sizes.1
  have body:=a.w.printedMatrix_exact a.graph a.conn List.mem_finRange n a.o
  have b:=sendBox body ((a.w.scheme a.o).sheet.boxed t.column.toEmbedding)
  have s:=sendBits body (a.w.rawWidth_exact a.o) (a.w.all_coefficients a.o t.column.toEmbedding)
  have ix:a.w.Column:=.inl (.inl (.inl (⟨0,Nat.zero_lt_succ _⟩,.inl a.o,.inl a.o)))
  have col:=t.column ix
  exact ⟨b,s,t.full,Nat.zero_lt_of_lt col.isLt⟩
#print axioms true_system
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
