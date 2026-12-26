import KiwiLean.R007.EndpointNoiseRotation
import KiwiLean.R007.ActualRareWingDecoder
/-! Bind the independent endpoint reserve to the genuine geometric sampler,
rather than adding independent noise to a previously sampled array.
The sampler is fixed before the monitored wall AND before the reserve gains. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.BlockFourier KiwiLean.R007.Gaussian
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def reserveDecode {ι:Type}{n:ℕ}(b:Fin n→ℝ)
    (z : (((Fin n ⊕ (ι ⊕ Bool)) → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)):
    (Fin n→ℝ)×(Fin n→ℝ):=
  mixedPair (fun i=>keepGain (b i)*noiseCellRead z.1.1 i+b i*z.1.2 i,z.2)

theorem rotated_cell_wings {Ω ι:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T:ℝ}(t k:ι→ℝ){L n:ℕ}(lp:0<L)(nl:n≤L)(h:ℕ→ℝ)(hp:∀i,0<h i)
    (b:Fin n→ℝ)(b0:∀i,0≤b i)(b1:∀i,b i≤1)
    (T₁:1≤T)(finish:log ((L:ℝ)+n)≤T)(times:∀i,t i∈Icc 0 T)(levels:∀i,0≤k i):
    let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
    let G:=normalCells (windowVars h hp) n
    MeasurePreserving (reserveDecode b) (((w.law J).prod G).prod G) (G.prod G):=by
  intro w G
  let _ : IsFiniteMeasure (w.law J):=by dsimp only [PriceWindow.law];infer_instance
  let _ : IsProbabilityMeasure G:=by dsimp only [G,normalCells];infer_instance
  have C:=true_local_cell_vector law t k lp nl h hp T₁ finish times levels
  have R:=(exact_rotated_cells (windowVars h hp) b b0 b1).comp (C.prod (MeasurePreserving.id G))
  exact (mixed_cell_pair (windowVars h hp) n).comp (R.prod (MeasurePreserving.id G))

theorem genuine_rotated_wing_packet {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{L n:ℕ}(lp:0<L)(_hn:0<n)(nl:n≤L)(h:ℕ→ℝ)(hp:∀i,0<h i)(_cap:∀i<n,h i≤1),
      let G:=normalCells (windowVars h hp) n
      let U:Measure unitInterval:=volume
      let H:=blockLaw (windowRates (n:=n) h hp)
      ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ), Measurable (Function.uncurry sample) ∧
       MeasurePreserving (fun z=>(sample z.1 z.2).1) (G.prod U) H ∧
       ∀(b:Fin n→ℝ)(_b0:∀i,0≤b i)(_b1:∀i,b i≤1),∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)
        (T₁:1≤T)(finish:log ((L:ℝ)+n)≤T)(times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i),
        let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
        let μ:=((w.law J).prod G).prod G
        let ν:=((w.kept J).prod G).prod G
        MeasurePreserving (fun z=>((sample (reserveDecode b z.1).1 z.2.1).1,
          (sample (reserveDecode b z.1).2 z.2.2).1)) (μ.prod (U.prod U)) (H.prod H) ∧
        ∀e:Bool,WingBound ν (P.real (w.accept J)*C) h hp L sample (fun z=>wingSide e (reserveDecode b z)):=by
  obtain ⟨C,cfin,price⟩:=single_price_window law
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro L n lp hn nl h hp cap G U H
  let _ : IsProbabilityMeasure G:=by dsimp only [G,normalCells];infer_instance
  obtain ⟨sample,sm,valid⟩:=rare_local_padded_decoder n hn h hp cap
  have self:PacketL2Bill G G 1:=by
    intro F hf
    rw [one_mul]
    have C2:(2:ℝ).HolderConjugate 2:=by rw [Real.holderConjugate_iff];norm_num
    have V:=ENNReal.lintegral_mul_le_Lp_mul_Lq G C2 hf.aemeasurable
      (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
    simpa only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ] using V
  have base:MeasurePreserving (fun z=>(sample z.1 z.2).1) (G.prod U) H :=
    (valid G G id (MeasurePreserving.id G) (K:=1) (by simp) self).1
  refine ⟨sample,sm,base,?_⟩
  intro b b0 b1 ι _ T t k T₁ finish times levels w μ ν
  have mp:Measurable (w.packet J):=Measurable.of_eval (fun i=>eval_meas J _)
  let _ : IsProbabilityMeasure (w.law J):=(Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  let _ : IsFiniteMeasure (w.kept J):=by unfold PriceWindow.kept;infer_instance
  let _ : IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure (((w.law J).prod G).prod G))
  let _ : IsFiniteMeasure ν:=inferInstanceAs (IsFiniteMeasure (((w.kept J).prod G).prod G))
  have E:MeasurePreserving (reserveDecode b) μ (G.prod G):=
    rotated_cell_wings law t k lp nl h hp b b0 b1 T₁ finish times levels
  refine ⟨two_draws_preserve E base,?_⟩
  intro e
  have B:PacketL2Bill ν μ (P (w.accept J)*C):=packet_bill_randomizer (packet_bill_randomizer (price w))
  have g:MeasurePreserving (fun z=>wingSide e (reserveDecode b z)) μ G:=by
    cases e
    · exact measurePreserving_fst.comp E
    · exact measurePreserving_snd.comp E
  have V:=valid μ ν _ g (ENNReal.mul_ne_top (measure_ne_top _ _) cfin) B
  refine ⟨V.2.1.mono (fun _ hz=>hz.2.2 L lp),?_⟩
  intro r hr he x hx
  simpa only [Measure.real,ENNReal.toReal_mul] using V.2.2 r hr he x hx
#print axioms genuine_rotated_wing_packet
end KiwiLean.R007.BlockApprox
