import KiwiLean.R007.WholeRetainedPacket
/-! Transmit the actual relative price to its single simultaneous physical
sample space. Both the coupling error inequality and the bad mass now
concern the very same coordinates on which all the integer cuts are read. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_wing_price {Ω B ι:Type} [Fintype B] [MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P] {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {L n:ℕ}(lp:0<L)(nl:n≤L)
    (h:ℕ→ℝ)(hp:∀i,0<h i){T:ℝ}(t k:ι→ℝ)(T₁:1≤T)(finish:Real.log ((L:ℝ)+n)≤T)
    (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i)(b:B)(e:Bool)
    (sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ))(ms:Measurable (Function.uncurry sample))(C:ℝ):
    let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
    let G:=normalCells (windowVars h hp) n
    let U:Measure unitInterval:=volume
    let Q:=((P.restrict (w.accept J)).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let g:=fun z:(Ω×Ω)×(B→unitInterval×unitInterval)=>wingSide e (mixedPair
      (fun i:Fin n=>J (logDyadicLoad L i.val h) z.1.1,fun i:Fin n=>J (logDyadicLoad L i.val h) z.1.2))
    let out:=fun z:(Ω×Ω)×(B→unitInterval×unitInterval)=>sample (g z) (wingSide e (z.2 b))
    WingBound ((w.kept J).prod G) (P.real (w.accept J)*C) h hp L sample (fun z=>wingSide e (decodeWings z)) →
    (∀ᵐz ∂Q, ∀d:ℕ,
       abs (∑i∈range n,rowWeight d L i*observedError h hp (out z).1 (g z) i)≤min 1 ((d:ℝ)/L)*(out z).2) ∧
    ∀r:ℕ,96≤r→Even r→∀x:ℝ,0<x→Q.real {z|x≤(out z).2}≤
       P.real (w.accept J)*C*Real.sqrt (slabC r*((2*(n:ℝ))^((1/2:ℝ)-1/192))^r/x^r):=by
  intro w G U Q g out bound
  let F:=fun z:(Ω×Ω)×(B→unitInterval×unitInterval)=>
     ((w.packet J z.1.1,fun i:Fin n=>J (logDyadicLoad L i.val h) z.1.2),wingSide e (z.2 b))
  have M:MeasurePreserving F Q (((w.kept J).prod G).prod U):=
    retained_local_in_whole law lp nl h hp t k T₁ finish times levels b e
  let f:=fun z:(((Fin n⊕(ι⊕Bool))→ℝ)×(Fin n→ℝ))=>wingSide e (decodeWings z)
  have fmeas:Measurable f:=by
    let a:Measurable (fun z:(((Fin n⊕(ι⊕Bool))→ℝ)×(Fin n→ℝ))=>noiseCellRead z.1):=
      Measurable.of_eval (fun i=>(measurable_pi_apply (X:=fun _:Fin n ⊕ (ι ⊕ Bool)=>ℝ) (Sum.inl i)).comp measurable_fst)
    have m:Measurable (@mixedPair n):=(mixed_cell_pair (windowVars h hp) n).measurable
    have d:=m.comp (a.prodMk measurable_snd)
    cases e
    · exact measurable_fst.comp d
    · exact measurable_snd.comp d
  let localOut:=fun z:((((Fin n⊕(ι⊕Bool))→ℝ)×(Fin n→ℝ))×unitInterval)=>sample (f z.1) z.2
  have E:Measurable (fun z=>(localOut z).2):=measurable_snd.comp
    (ms.comp ((fmeas.comp measurable_fst).prodMk measurable_snd))
  constructor
  · exact M.quasiMeasurePreserving.ae bound.1
  · intro r hr he x hx
    have priced:=bound.2 r hr he x hx
    exact (global_packet_event M {z|x≤(localOut z).2} (measurableSet_le measurable_const E)).trans_le priced
#print axioms realised_wing_price
end KiwiLean.R007.BlockApprox
