import KiwiLean.R007.ActualRareWingDecoder
/-! Lift a retained-packet estimate into the original simultaneous two-white-sheet,
many-independent-uniforms coupling. This is the same kept measure for every block:
the event reads the global difference sheet and depends on no block-specific
auxiliary randomness. Arbitrary Borel tests include the true decoded error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem retained_local_in_whole {Ω B ι:Type} [Fintype B] [MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P] {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {L n:ℕ}(lp:0<L)(nl:n≤L)
    (h:ℕ→ℝ)(hp:∀i,0<h i){T:ℝ}(t k:ι→ℝ)(T₁:1≤T)(finish:Real.log ((L:ℝ)+n)≤T)
    (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i)(b:B)(e:Bool):
    let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
    let G:=normalCells (windowVars h hp) n
    let U:Measure unitInterval:=volume
    let Random:=Measure.pi fun _:B=>U.prod U
    let W:=fun z:(Ω×Ω)×(B→unitInterval×unitInterval)=>
      ((w.packet J z.1.1,fun i:Fin n=>J (logDyadicLoad L i.val h) z.1.2),wingSide e (z.2 b))
    MeasurePreserving W (((P.restrict (w.accept J)).prod P).prod Random) (((w.kept J).prod G).prod U):=by
  intro w G U Random W
  have K:MeasurePreserving (w.packet J) (P.restrict (w.accept J)) (w.kept J):=
    ⟨Measurable.of_eval (fun i=>eval_meas J _),rfl⟩
  have S:MeasurePreserving (fun z i=>J (logDyadicLoad L i.val h) z) P G:=
    log_dyadic_white_cells J law L n h hp
  have one:MeasurePreserving (fun z:unitInterval×unitInterval=>wingSide e z) (U.prod U) U:=by
    cases e
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  exact (K.prod S).prod (one.comp (measurePreserving_eval (fun _:B=>U.prod U) b))

theorem global_packet_event {S X:Type*} [MeasurableSpace S] [MeasurableSpace X] {μ:Measure S}
    {ν:Measure X}{f:S→X} (mp:MeasurePreserving f μ ν) (A:Set X)(mA:MeasurableSet A):
    μ.real (f ⁻¹' A)=ν.real A:=by
  unfold Measure.real;rw [←mp.map_eq,Measure.map_apply mp.measurable mA]
#print axioms retained_local_in_whole
end KiwiLean.R007.BlockApprox
