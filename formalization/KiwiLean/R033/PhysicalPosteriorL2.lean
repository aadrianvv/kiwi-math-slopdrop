import KiwiLean.R033.ClippedSingleMarkPrice
import KiwiLean.R033.SectionFacade
import KiwiLean.R033.SparseWeightReady
import KiwiLean.R033.WindowChainBridge
/-! Unconditional, uniform posterior price on an original selected mark.
Tests are the actual continuous physical Gaussian windows; a positive
lower bound on their tiny probability is neither assumed nor needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem physical_posterior_l2_price (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y]{q b:ℝ}(pos:0<q)(bp:0<b),2*q≤b→
      ∀(n:ℕ)(R:PathLaw (windowKernel (cutDyad q b n) b))(p:Fin n→Prop)[DecidablePred p]
      (j:{i//¬p i}), (∀i:{k//¬p k},i=j)→
      ∀(S:Set ℝ),S.Nonempty→(∀x∈S,q≤exp x ∧ exp x≤b)→
      ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
      ∀(ν:Measure Y)[IsProbabilityMeasure ν](u:Y→F.Ω×F.Ω),MeasurePreserving u ν (F.μ.prod F.μ)→
      ∀e:Y→ℝ,(∀y,0≤e y)→MemLp e 2 ν→
      let V:=Measure.pi fun _:{i//¬p i}=>ν
      let L:=(Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ
      let A:=doubleSection (pairedReads (fun _:{i//¬p i}=>u))
        (selectedKacWindow F pos bp n R p S k) (selectedKacWindow F pos bp n R p S h)
      ((∫z in A,e (z.1 j) ∂V.prod (L.prod L))/(V.prod (L.prod L)).real A)^2≤
        (∫y,e y^2 ∂ν)*C:=by
  obtain ⟨W,mw,hm,dom⟩:=true_clipped_one_density F window_chain_ready (light_section_rates (by norm_num)) (sparse_weight_ready F)
  obtain ⟨C,c0,Sq⟩:=hm 2
  refine ⟨C^2,sq_pos_of_pos c0,?_⟩
  intro Y mY q b q0 b0 w n R p d j al S ne range k h ck ch hk hh ν hν u U e e0 e2
  let a:=liteStart q j.val.val
  have ap:0<a:=litePos q0 _
  obtain ⟨ii,cap⟩:=Sq a ap
  have i2:MemLp (W a) 2 F.μ:=(memLp_two_iff_integrable_sq (mw a ap).1.aestronglyMeasurable).2 ii
  have H:=clipped_single_mark_price F window_chain_ready W (fun q pos=>(mw q pos).1)
    (fun q pos=>(mw q pos).2) dom q0 b0 w n R p j al S ne range k h ck ch hk hh ν u U e e0 e2 i2
  apply H.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg (fun _=>sq_nonneg _)) cap 2)
    (integral_nonneg (fun _=>sq_nonneg _))
#print axioms physical_posterior_l2_price
end KiwiLean.R033
