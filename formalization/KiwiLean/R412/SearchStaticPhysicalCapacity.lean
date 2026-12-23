import KiwiLean.R412.SearchStaticPageQuotes
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter BitWork Adaptive
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
attribute [local irreducible] fixedNamePower PriceCase.put readSupplyRegisters readGateRegisters sourceScan SweepSource.reg
theorem bareCode_gate_register_work (h:ℕ) : ∃k:ℕ,∀(H:Diagram V E)(n:ℕ)(bits:List Bool)(L:SourceLaws n bits)
    (len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected)(p:FieldPage (JointField H h) n),
    p∈(bareCode H h n bits L len hn con).1→∀imageV raw,p.2=some (imageV,raw)→(readGateRegisters imageV).2≤(n+2)^k := by
  let e:=fixedNamePower h
  have B:PriceCase.Grow (fun a:PriceCase h e=>gateQuote a.sweepSource):=
    (@PriceCase.sweepSource_size h e).trans (gateQuote_growth.pull (fun a:PriceCase h e=>a.sweepSource))
  obtain ⟨k,K⟩:=B
  refine ⟨k,?_⟩;intro H n bits L len hn con p hp imageV raw hv
  let Q:ImagePredicate H h:=fun m _ _ _ _ v=>(readGateRegisters v).2≤(m+2)^k
  exact bareImage_projection (h:=h) H Q (fun a s u _=>(a.gateCostAt (H:=H) s u).le.trans (K a)) n bits L len hn con p hp (imageV,raw) hv
theorem bareCode_coin_capacity (h:ℕ) : ∃k:ℕ,∀(H:Diagram V E)(n:ℕ)(bits:List Bool)(L:SourceLaws n bits)
    (len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected)(p:FieldPage (JointField H h) n),
    p∈(bareCode H h n bits L len hn con).1→∀imageV raw,p.2=some (imageV,raw)→(readSupplyRegisters imageV).2+(readSupplyRegisters imageV).1.2.fairBits≤(n+2)^k := by
  let e:=fixedNamePower h
  have B:PriceCase.Grow (fun a:PriceCase h e=>coinQuote a.sweepSource):=
    (@PriceCase.sweepSource_size h e).trans (coinQuote_growth.pull (fun a:PriceCase h e=>a.sweepSource))
  obtain ⟨k,K⟩:=B
  refine ⟨k,?_⟩;intro H n bits L len hn con p hp imageV raw hv
  let Q:ImagePredicate H h:=fun m _ _ _ _ v=>(readSupplyRegisters v).2+(readSupplyRegisters v).1.2.fairBits≤(m+2)^k
  exact bareImage_projection (h:=h) H Q (fun a s u _=>(a.coinCostAt (H:=H) s u).le.trans (K a)) n bits L len hn con p hp (imageV,raw) hv
theorem bareCode_coin_register_work (h:ℕ) : ∃k:ℕ,∀(H:Diagram V E)(n:ℕ)(bits:List Bool)(L:SourceLaws n bits)
    (len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected)(p:FieldPage (JointField H h) n),
    p∈(bareCode H h n bits L len hn con).1→∀imageV raw,p.2=some (imageV,raw)→(readSupplyRegisters imageV).2≤(n+2)^k := by
  obtain ⟨k,K⟩:=bareCode_coin_capacity (V:=V) (E:=E) h
  exact ⟨k,fun H n bits L len hn con p hp imageV raw hv=>(Nat.le_add_right ..).trans (K H n bits L len hn con p hp imageV raw hv)⟩
#print axioms bareCode_coin_capacity
#print axioms bareCode_gate_register_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
