import KiwiLean.R412.SearchStaticPayloadSyntax
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E]
attribute [local irreducible] bareCode PriceCase.put
theorem bareImage_projection (H:Diagram V E) (Q:ImagePredicate H h)
    (ok:∀(a:PriceCase h (fixedNamePower h))(s:a.z.2.key.Script)(host:HostPass H a.z.2.key),
      a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w →
      Q a.n a.rows a.o a.z s (a.put H s host a.d rfl).1) (n:ℕ)(bits:List Bool)(L:SourceLaws n bits)(len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected)(p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1)(v:PageMeta H p.1.1 p.1.2.1×List RawLine)(hv:p.2=some v):
    Q n (tapeCells n bits).1 (firstVertex n hn) p.1.1 p.1.2.1 v.1 := by
  exact bareCode_payload_contract (h:=h) H (imageProject H Q) (fun a s host W=>ok a s host W) n bits L len hn con p hp v hv
#print axioms bareImage_projection
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
