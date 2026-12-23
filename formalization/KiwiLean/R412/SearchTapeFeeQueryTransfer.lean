import KiwiLean.R412.SearchTapeFeeOnPage
import KiwiLean.R412.SearchStaticSourceProvenance
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid Stretch.Cone.Run
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
attribute [local irreducible] Shape.PreparedRow.toCode fixedNamePower PriceCase.put acceptedLP
  Shape.prepareRow readSupplyRegisters PriceCase.positiveCap PageMeta.tryPositive PageMeta.storedSubmit
set_option backward.isDefEq.respectTransparency true
theorem feeQuery_at_case (J c:ℕ)(paid:PresentPageBill H h J)
    (uniform:∀ a:PriceCase h (fixedNamePower h),a.positiveCap ((a.n+2)^J)≤(a.n+2)^c)
    (a:PriceCase h (fixedNamePower h))(s:a.z.2.key.Script)(host:HostPass H a.z.2.key):
    feeQuery c H a.n a.rows a.o a.z s ((a.put H s host a.d rfl).1,a.charge.1):=by
  let : Nonempty a.z.2.key.Cells:=host.2
  obtain ⟨p,hp⟩:=host.1
  let C:=a.w.toCode p s a.o List.mem_finRange
  let pg:=a.put_page_eq H s host a.d rfl p hp
  let wid:=(a.expectedRegisters p s hp).words
  exact feeQuery_transfer c H a.rows a.o a.z s (a.put H s host a.d rfl).1 (a.expectedPage H s p)
    a.charge.1 C.words (a.positiveCap ((a.n+2)^J)) pg wid (paid a p s hp) (uniform a)
#print axioms feeQuery_at_case
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
