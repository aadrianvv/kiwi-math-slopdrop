import KiwiLean.R412.SearchStaticPayloadViews
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E]
attribute [local irreducible] bareCode PriceCase.put rawProject imageProject
set_option maxHeartbeats 2400 in
theorem bareRaw_projection (H:Diagram V E) (Q:RawPredicate h)
    (ok:∀(a:PriceCase h (fixedNamePower h))(s:a.z.2.key.Script)(_host:HostPass H a.z.2.key),
      a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w →
      Q a.n a.rows a.o a.z s a.charge.1) (n:ℕ)(bits:List Bool)(L:SourceLaws n bits)(len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected)(p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1)(v:PageMeta H p.1.1 p.1.2.1×List RawLine)(hv:p.2=some v):
    Q n (tapeCells n bits).1 (firstVertex n hn) p.1.1 p.1.2.1 v.2 := by
  apply rawProject_out (h:=h) H Q n (tapeCells n bits).1 (firstVertex n hn) p.1.1 p.1.2.1 v
  apply bareCode_payload_contract (h:=h) H (rawProject (h:=h) H Q) _ n bits L len hn con p hp v hv
  intro a s host W
  exact rawProject_value (h:=h) H Q a.n a.rows a.o a.z s (a.put H s host a.d rfl).1 a.charge.1 (ok a s host W)
#print axioms bareRaw_projection
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
