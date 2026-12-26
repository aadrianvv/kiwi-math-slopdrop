import KiwiLean.R007.DecodedRareTail
import KiwiLean.R007.LocalPaddedDecoder
import KiwiLean.R007.WeightedPrefix
/-! Genuine geometric prefix coupling after rare reference monitoring.
Output letters keep their genuine product-geometric marginal *before* size
and survival conditioning; the latter does not preserve independence. The
same draw works for every prefix and every even moment order ≥96. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open KiwiLean.R007.Gaussian
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem rare_local_padded_decoder (n:ℕ)(hn:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1):
    ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ),
    Measurable (Function.uncurry sample) ∧
    ∀{Ω:Type} [MeasurableSpace Ω] (μ ν:Measure Ω) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
      (g:Ω→Fin n→ℝ)(_G:MeasurePreserving g μ (normalCells (windowVars h hp) n))
      {K:ℝ≥0∞}, K≠⊤ → PacketL2Bill ν μ K →
      let P:=μ.prod (volume:Measure unitInterval)
      let Q:=ν.prod (volume:Measure unitInterval)
      let out:=fun z:Ω×unitInterval=>sample (g z.1) z.2
      MeasurePreserving (fun z=>(out z).1) P (blockLaw (windowRates h hp)) ∧
      (∀ᵐz ∂Q, 0≤(out z).2 ∧
        (∀t≤n, |pref (observedError h hp (out z).1 (g z.1)) t|≤(out z).2) ∧
        ∀L:ℕ,0<L→∀k:ℕ,|∑i∈range n,rowWeight k L i*observedError h hp (out z).1 (g z.1) i|≤
             min 1 ((k:ℝ)/L)*(out z).2) ∧
      ∀r:ℕ,96≤r→Even r→∀x:ℝ,0<x→Q.real {z|x≤(out z).2}≤
        K.toReal*Real.sqrt (slabC r*((2*(n:ℝ))^((1/2:ℝ)-1/192))^r/x^r):=by
  obtain ⟨sample,ms,valid⟩:=local_padded_sampler n hn h hp cap
  refine ⟨sample,ms,?_⟩
  intro Ω _ μ ν _ _ g G K hf dose P Q out
  have B:PacketL2Bill Q P K:=packet_bill_randomizer dose
  have raw:=valid μ g G
  have ac:Q≪P:=packet_bill_abs hf B
  have mg:Measurable out:=ms.comp ((G.measurable.comp measurable_fst).prodMk measurable_snd)
  have ex : ∀ᵐz ∂Q, 0≤(out z).2 ∧ ∀t≤n, |pref (observedError h hp (out z).1 (g z.1)) t|≤(out z).2 := ac.ae_le raw.2.1
  refine ⟨raw.1,ex.mono (fun z hz=>⟨hz.1,hz.2,fun L LP k=>
    actual_durfee_weighted_error k L n LP _ _ hz.2⟩),?_⟩
  intro r hr he x hx
  obtain ⟨integ,moment⟩:=raw.2.2 r hr he
  exact normalized_packet_tail hf B (fun z=>(out z).2) (measurable_snd.comp mg)
    (raw.2.1.mono fun _ H=>H.1) r integ moment hx

#print axioms rare_local_padded_decoder
end KiwiLean.R007.BlockApprox
