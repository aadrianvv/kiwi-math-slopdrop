import KiwiLean.R007.RotatedRetainedProjection
/-! Push the genuine rare-wall local L² likelihood through the *joint*
two-wing decoder. The observed discrete pair is then dominated by the
ordinary product of its true packet laws on the natural survival scale,
despite its two components being dependent after retention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem decoded_packet_push_bill {S Y:Type*}[MeasurableSpace S][MeasurableSpace Y]
    {ν μ:Measure S}{H:Measure Y}{K:ℝ≥0∞}(B:PacketL2Bill ν μ K)
    {f:S→Y}(law:MeasurePreserving f μ H):PacketL2Bill (ν.map f) H K:=by
  intro F mF
  rw [←law.map_eq,lintegral_map mF law.measurable,
      lintegral_map (mF.pow_const (2:ℝ)) law.measurable]
  exact B (F ∘ f) (mF.comp law.measurable)

set_option maxHeartbeats 600000 in
theorem true_two_wing_packet_likelihood {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀{ι B E:Type}[Fintype B][MeasurableSpace E][Countable ι]
    {T:ℝ}(t k:ι→ℝ){L n:ℕ}(_lp:0<L)(_nl:n≤L)(h:ℕ→ℝ)(hp:∀i,0<h i)
    (gain:Fin n→ℝ)(_g0:∀i,0≤gain i)(_g1:∀i,gain i≤1)(_T1:1≤T)(_fin:log ((L:ℝ)+n)≤T)
    (_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i)(b:B)(H:Measure E)[IsProbabilityMeasure H]
    (draw:(Fin n→ℝ)×unitInterval→E)
    (_base:MeasurePreserving draw ((normalCells (windowVars h hp) n).prod volume) H),
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let w:=fun (z:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) z
    let out:=fun z:X=>
      let g:=realWingChannels gain ((w z.1.1.1,w z.1.1.2),w z.1.2)
      (draw (g.1,(z.2 b).1),draw (g.2,(z.2 b).2))
    Measurable out ∧ PacketL2Bill (Q.map out) (H.prod H) (P A*C):=by
  obtain ⟨C,cfin,price⟩:=single_price_window law
  refine ⟨C,cfin,?_⟩
  intro ι B E _ _ _ T t k L n lp nl h hp gain g0 g1 T1 fin times levels b H _ draw base U A Q X w out
  let c:=dyadicPriceWindow t k lp nl h T1 fin times levels
  let G:=normalCells (windowVars h hp) n
  let _ : IsProbabilityMeasure G:=by dsimp only [G,normalCells];infer_instance
  have mc:Measurable (c.packet J):=Measurable.of_eval (fun _=>eval_meas J _)
  let _ : IsProbabilityMeasure (c.law J):=(Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  let _ : IsFiniteMeasure (c.kept J):=by unfold PriceWindow.kept;infer_instance
  let μ:=(((c.law J).prod G).prod G).prod (U.prod U)
  let ν:=(((c.kept J).prod G).prod G).prod (U.prod U)
  let D:=fun z:(((((Fin n⊕(ι⊕Bool))→ℝ)×(Fin n→ℝ))×(Fin n→ℝ))×(unitInterval×unitInterval))=>
    let v:=reserveDecode gain z.1
    (draw (v.1,z.2.1),draw (v.2,z.2.2))
  have Dlaw:MeasurePreserving D μ (H.prod H):=two_draws_preserve
    (rotated_cell_wings law t k lp nl h hp gain g0 g1 T1 fin times levels) base
  have LB:PacketL2Bill ν μ (P A*C):=packet_bill_randomizer (packet_bill_randomizer (packet_bill_randomizer (price c)))
  let F:=fun z:X=>(((c.packet J z.1.1.1,w z.1.1.2),w z.1.2),z.2 b)
  have C₁:MeasurePreserving (c.packet J) (P.restrict A) (c.kept J):=⟨mc,rfl⟩
  have W:MeasurePreserving w P G:=log_dyadic_white_cells J law L n h hp
  have M:MeasurePreserving F Q ν:=((C₁.prod W).prod W).prod (measurePreserving_eval (fun _:B=>U.prod U) b)
  refine ⟨Dlaw.measurable.comp M.measurable,?_⟩
  change PacketL2Bill (Q.map (D ∘ F)) _ _
  rw [←Measure.map_map Dlaw.measurable M.measurable,M.map_eq]
  exact decoded_packet_push_bill LB Dlaw

#print axioms true_two_wing_packet_likelihood
end KiwiLean.R007.BlockApprox
