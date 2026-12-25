import KiwiLean.R007.PermanentMarkedWing
import KiwiLean.R007.RareLocalDecoder
/-! One countable reservoir of permanent entrance decoders. In each block,
the exponential marks, not only their laws, persist as d and M vary.
Conditional path certificates use the same local auxiliary uniform; the
reference-conditioned law is never assumed to preserve independence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open KiwiLean.R007.BlockFourier KiwiLean.R007.Gaussian
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem permanent_rare_block (L:ℕ)(lp:0<L):
    let h:=fun _:ℕ=>1/(L:ℝ)
    let hp:∀i,0<h i:=fun _=>one_div_pos.mpr (by exact_mod_cast lp)
    let G:=normalCells (windowVars h hp) L
    ∃sample:(Fin L→ℝ)→unitInterval→((Fin L→ℝ)×ℝ),Measurable (Function.uncurry sample) ∧
    ∀{Ω:Type}[MeasurableSpace Ω](μ ν:Measure Ω)[IsProbabilityMeasure μ][IsFiniteMeasure ν]
      (g:Ω→Fin L→ℝ)(_G:MeasurePreserving g μ G)
      {K:ℝ≥0∞},K≠⊤→PacketL2Bill ν μ K→
      let P:=μ.prod (volume:Measure unitInterval)
      let Q:=ν.prod (volume:Measure unitInterval)
      let z:=fun v:Ω×unitInterval=>sample (g v.1) v.2
      MeasurePreserving (fun v=>(z v).1) P (expNoise L) ∧
      (∀a:Fin L→ℝ,∀ap:∀i,0<a i,MeasurePreserving (fun v i=>rounded (a i) ((z v).1 i))
        P (blockLaw (fun i=>expSuccess (a i) (ap i)))) ∧
      (∀ᵐv ∂Q,0≤(z v).2 ∧
        (∀k:ℕ,abs (∑i∈range L,rowWeight k L i*observedError h hp
             (fun j=>rounded (h j.val) ((z v).1 j)) (g v.1) i)≤min 1 ((k:ℝ)/L)*(z v).2) ∧
        ∀a:Fin L→ℝ,∀ap:∀i,0<a i,∀s:Finset (Fin L),∀w:Fin L→ℝ,
          |(∑i∈s,w i*(a i*centeredGeo (expSuccess (a i) (ap i)) (rounded (a i) ((z v).1 i))))-
           (∑i∈s,w i*(h i.val*centeredGeo (expSuccess (h i.val) (hp i.val)) (rounded (h i.val) ((z v).1 i))))|≤
             ∑i∈s,|w i| * (a i+h i.val)) ∧
      ∀p:ℕ,96≤p→Even p→∀x:ℝ,0<x→Q.real {v|x≤(z v).2}≤
        K.toReal*Real.sqrt (slabC p*((2*(L:ℝ))^((1/2:ℝ)-1/192))^p/x^p):=by
  intro h hp G
  have cap:∀i<L,h i≤1:=fun _ _=>(div_le_one (by exact_mod_cast lp)).2 (by exact_mod_cast lp)
  obtain ⟨draw,md,A⟩:=permanent_marked_wing L lp h hp cap
  refine ⟨draw,md,?_⟩;intro Ω _ μ ν _ _ g law K kf price P Q z
  obtain ⟨original,all,good,mom⟩:=A μ g law
  have B:PacketL2Bill Q P K:=packet_bill_randomizer price
  have ac:Q≪P:=packet_bill_abs kf B
  have mc:Measurable z:=md.comp ((law.measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨original,all,?_,?_⟩
  · have R:=original.quasiMeasurePreserving.ae (stable_all_temperatures (fun i:Fin L=>h i.val) (fun i=>hp i.val))
    filter_upwards [ac.ae_le good,ac.ae_le R] with v hv hr
    exact ⟨hv.1,(fun k=>actual_durfee_weighted_error k L L lp _ _ hv.2),hr⟩
  · intro p p96 even x xp
    obtain ⟨integ,high⟩:=mom p p96 even
    exact normalized_packet_tail kf B (fun v=>(z v).2) (measurable_snd.comp mc)
      (good.mono fun _ hz=>hz.1) p integ high xp
#print axioms permanent_rare_block
end KiwiLean.R007.BlockApprox
