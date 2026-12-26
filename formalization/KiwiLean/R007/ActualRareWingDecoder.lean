import KiwiLean.R007.ActualLogPacket
import KiwiLean.R007.RareLocalDecoder
import KiwiLean.R007.TwoWingResampling
/-! Genuine finite Gibbs input for the sharp rare-event comparison.
There is one uniform price constant over all dyadic packets, every
finite duration and all countably monitored nonnegative Gaussian walls.
The base joint law of the two integer wings is exactly correct. Each
conditioned weighted error has its own uniform polynomial bound,
relative to the mass of this same wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.BlockFourier KiwiLean.R007.Gaussian
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def wingSide {X:Type*} (e:Bool)(z:X×X):X:=if e then z.2 else z.1

def WingBound {S:Type}[MeasurableSpace S] (ν:Measure S) (price:ℝ)
    {n:ℕ}(h:ℕ→ℝ)(hp:∀i,0<h i)(L:ℕ)(sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ))
    (g:S→Fin n→ℝ):Prop:=
  let Q:=ν.prod (volume:Measure unitInterval)
  let out:=fun z:S×unitInterval=>sample (g z.1) z.2
  (∀ᵐz ∂Q, ∀k:ℕ,
    |∑i∈range n,rowWeight k L i*observedError h hp (out z).1 (g z.1) i|≤
             min 1 ((k:ℝ)/L)*(out z).2) ∧
  ∀r:ℕ,96≤r→Even r→∀x:ℝ,0<x→Q.real {z|x≤(out z).2}≤
        price*Real.sqrt (slabC r*((2*(n:ℝ))^((1/2:ℝ)-1/192))^r/x^r)

theorem genuine_rare_wing_packet {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{L n:ℕ}(lp:0<L)(_hn:0<n)(nl:n≤L)(h:ℕ→ℝ)(hp:∀i,0<h i)(_cap:∀i<n,h i≤1),
      let G:=normalCells (windowVars h hp) n
      let U:Measure unitInterval:=volume
      let H:=blockLaw (windowRates (n:=n) h hp)
      ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ), Measurable (Function.uncurry sample) ∧
       MeasurePreserving (fun z=>(sample z.1 z.2).1) (G.prod U) H ∧
       ∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)
        (T₁:1≤T)(finish:log ((L:ℝ)+n)≤T)(times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i),
        let w:=dyadicPriceWindow t k lp nl h T₁ finish times levels
        let μ:=(w.law J).prod G
        let ν:=(w.kept J).prod G
        MeasurePreserving (fun z=>((sample (decodeWings z.1).1 z.2.1).1,
          (sample (decodeWings z.1).2 z.2.2).1)) (μ.prod (U.prod U)) (H.prod H) ∧
        ∀e:Bool,WingBound ν (P.real (w.accept J)*C) h hp L sample (fun z=>wingSide e (decodeWings z)):=by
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
  intro ι _ T t k T₁ finish times levels w μ ν
  have mp:Measurable (w.packet J):=Measurable.of_eval (fun i=>eval_meas J _)
  let _ : IsProbabilityMeasure (w.law J):=(Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  let _ : IsFiniteMeasure (w.kept J):=by unfold PriceWindow.kept;infer_instance
  let _ : IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure ((w.law J).prod G))
  let _ : IsFiniteMeasure ν:=inferInstanceAs (IsFiniteMeasure ((w.kept J).prod G))
  have E:MeasurePreserving decodeWings μ (G.prod G):=
    true_local_wing_pair law t k lp nl h hp T₁ finish times levels
  refine ⟨two_draws_preserve E base,?_⟩
  intro e
  have B:PacketL2Bill ν μ (P (w.accept J)*C):=packet_bill_randomizer (price w)
  have g:MeasurePreserving (fun z=>wingSide e (decodeWings z)) μ G:=by
    cases e
    · exact measurePreserving_fst.comp E
    · exact measurePreserving_snd.comp E
  have V:=valid μ ν _ g (ENNReal.mul_ne_top (measure_ne_top _ _) cfin) B
  refine ⟨V.2.1.mono (fun _ hz=>hz.2.2 L lp),?_⟩
  intro r hr he x hx
  simpa only [Measure.real,ENNReal.toReal_mul] using V.2.2 r hr he x hx
#print axioms genuine_rare_wing_packet
end KiwiLean.R007.BlockApprox
