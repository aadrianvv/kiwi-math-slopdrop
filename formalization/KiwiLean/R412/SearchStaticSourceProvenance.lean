import KiwiLean.R412.SearchStaticJointMachine
import KiwiLean.R412.SearchStaticFieldEvidence
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
theorem bareCode_payload_contract (H:Diagram V E) (P:∀n:ℕ,Cells n→Fin n→(z:SerialCell h (Fin n))→
    (s:z.2.key.Script)→PageMeta H z s×List RawLine→Prop)
    (use:∀(a:PriceCase h (fixedNamePower h))(s:a.z.2.key.Script)(host:HostPass H a.z.2.key),
      a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w →
      P a.n a.rows a.o a.z s ((a.put H s host a.d rfl).1,a.charge.1))
    (n:ℕ)(bits:List Bool)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected)
    (p:FieldPage (JointField H h) n)(hp:p∈(bareCode H h n bits L len hn con).1)(v:PageMeta H p.1.1 p.1.2.1×List RawLine)
    (hv:p.2=some v) : P n (tapeCells n bits).1 (firstVertex n hn) p.1.1 p.1.2.1 v := by
  apply printFields_preserves H (jointWriter H) P _ n bits L len hn con p hp v hv
  intro a s host W
  rw [jointWriter_image];exact use a s host W
#print axioms bareCode_payload_contract
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
