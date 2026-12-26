import KiwiLean.R007.LocalStableBlock
import KiwiLean.R007.LocalPaddedDecoder
/-! Bind the *same* normalized local white input to a permanent iid exponential
packet AND its quantitative path witness. Rounding this packet at every later
temperature thus happens on one Borel decoder, with no law-selection continuity
assumption at the microscopic end. The retained object is the native supremum
error with power saving, not only the unmarked exponential marginal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open KiwiLean.R007.BlockFourier
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem permanent_marked_wing (n:ℕ)(hn:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1):
    let G:=normalCells (windowVars h hp) n
    ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℝ)×ℝ), Measurable (Function.uncurry sample) ∧
    ∀{Ω:Type}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
      (g:Ω→Fin n→ℝ)(_G:MeasurePreserving g P G),
      let Q:=P.prod (volume:Measure unitInterval)
      let out:=fun z:Ω×unitInterval=>sample (g z.1) z.2
      MeasurePreserving (fun z=>(out z).1) Q (expNoise n) ∧
      (∀a:Fin n→ℝ,∀ap:∀i,0<a i,
        MeasurePreserving (fun z i=>rounded (a i) ((out z).1 i)) Q (blockLaw (fun i=>expSuccess (a i) (ap i)))) ∧
      (∀ᵐz ∂Q,0≤(out z).2 ∧ ∀t≤n, |pref (observedError h hp (fun i=>rounded (h i.val) ((out z).1 i)) (g z.1)) t|≤(out z).2) ∧
      ∀p:ℕ,96≤p→Even p→Integrable (fun z=>(out z).2^p) Q ∧
         (∫z,(out z).2^p ∂Q)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p:=by
  intro G
  let _ : IsProbabilityMeasure G:=by dsimp only [G,normalCells];infer_instance
  let U:Measure unitInterval:=volume
  let μ:=G.prod U
  obtain ⟨draw,md,valid⟩:=local_padded_sampler n hn h hp cap
  let x:=fun z:(Fin n→ℝ)×unitInterval=>(draw z.1 z.2).1
  let e:=fun z:(Fin n→ℝ)×unitInterval=>(draw z.1 z.2).2
  have me:Measurable e:=measurable_snd.comp md
  have base:=valid G id (MeasurePreserving.id G)
  have ug:μ.map Prod.fst=G:=measurePreserving_fst.map_eq
  obtain ⟨s,ms,law⟩:=permanent_seed (fun i:Fin n=>h i.val) (fun i=>hp i.val) μ x Prod.fst measurable_fst base.1
  refine ⟨fun z u=>((s z u).2,e (s z u).1),(measurable_snd.comp ms).prodMk (me.comp (measurable_fst.comp ms)),?_⟩
  intro Ω _ P _ g hg Q out
  have tagged:=law P g (by rw [ug];exact hg)
  let v:=fun z:Ω×unitInterval=>(s (g z.1) z.2).1
  have V:MeasurePreserving v Q μ:=tagged.1
  refine ⟨tagged.2.1,tagged.2.2.2,?_,?_⟩
  · filter_upwards [tagged.2.2.1,V.quasiMeasurePreserving.ae base.2.1] with z eq fine
    have same:(fun i:Fin n=>rounded (h i.val) ((out z).1 i))=x (v z):=funext eq.2
    change 0≤e (v z) ∧ ∀t≤n,|pref (observedError h hp (fun i=>rounded (h i.val) ((out z).1 i)) (g z.1)) t|≤e (v z)
    rw [same,←eq.1]
    exact fine
  · intro p hl he
    have a:=base.2.2 p hl he
    have same:(∫z,e (v z)^p ∂Q)=(∫w,e w^p ∂μ):=
      V.hasLaw.integral_comp (f:=fun w=>e w^p) (me.pow_const p).aestronglyMeasurable
    exact ⟨V.hasLaw.integrable_comp (f:=fun w=>e w^p) a.1,same.trans_le a.2⟩
#print axioms permanent_marked_wing
end KiwiLean.R007.BlockApprox
