import KiwiLean.R033.ClippedSparseSection
import KiwiLean.R033.SparseWeightInput
/-! An actual pointwise posterior-density bound for arbitrary selected marked
blocks (not necessarily adjacent, last block may be cut). No assumption on
which other coordinates are attached to a block: only the Brownian marginal
of its noise readout matters. All orders of the per-block cost are available,
with constants independent of the degree and selected subset. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem clipped_sparse_weighted_density (F:FBM.{0} (1/2)) (chain:WindowChainInput)
    (truePrice:∃K A:ℝ,0≤K ∧ 0<A ∧ FamilySectionInput (1/2) K A)(wt:SparseWeightInput F):
    ∃W:ℝ→F.Ω→ℝ,(∀q,0<q→Measurable (W q) ∧ ∀z,0≤W q z) ∧
    (∀j:ℕ,∃C:ℝ,0<C ∧ ∀q:ℝ,0<q→Integrable (fun z=>W q z^j) F.μ ∧ (∫z,W q z^j ∂F.μ)≤C) ∧
    ∀{Y:Type}[MeasurableSpace Y]{q b:ℝ}(pos:0<q)(bp:0<b),2*q≤b→∀(n:ℕ)
      (R:PathLaw (windowKernel (cutDyad q b n) b))(ν:Fin n→Measure Y)[∀i,IsProbabilityMeasure (ν i)]
      (U:Fin n→Y→F.Ω),(∀i,MeasurePreserving (U i) (ν i) F.μ)→
      ∀(S:Set ℝ),S.Nonempty→(∀x∈S,q≤exp x ∧ exp x≤b)→∀k:ℝ→ℝ,Continuous k→(∀x∈S,0≤k x)→
      ∀(p:Fin n→Prop)[DecidablePred p](v:{i//¬p i}→Y),
      let L:=(Measure.pi (fun i:Subtype p=>ν i.val)).prod R.μ
      let P:=(Measure.pi ν).prod R.μ
      L.real {w|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (fillSelection p w.1 v i)) w.2 t≤k t} ≤
        P.real {z|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (z.1 i)) z.2 t≤k t} *
        ∏i,W (liteStart q i.val.val) (U i.val (v i)):=by
  obtain ⟨K,A,k0,a0,M⟩:=clipped_sparse_brownian_section F chain truePrice
  obtain ⟨D,d,D0,dp,W,HW,CP⟩:=wt a0 k0
  refine ⟨W,(fun q q0=>⟨(HW q q0).1,(HW q q0).2.1⟩),CP,?_⟩
  intro Y mY q b pos bp cap n R ν hν U hU S ne range k ck hk p dec v
  let L:=(Measure.pi (fun i:Subtype p=>ν i.val)).prod R.μ
  let P:=(Measure.pi ν).prod R.μ
  let Z:=P.real {z|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (z.1 i)) z.2 t≤k t}
  let B:=L.real {w|∀t∈S,clippedChainRead F pos bp n R (fun i=>U i (fillSelection p w.1 v i)) w.2 t≤k t}
  let h:=fun (i:{j//¬p j})(y:Y)=>liteWeightedHeight (q:=q) F i.val.val (U i.val y)
  let w:=fun (i:{j//¬p j})=>W (liteStart q i.val.val) (U i.val (v i))
  have raw:=M pos bp cap n R ν U hU S ne range k ck hk p (fun _=>D) (fun _=>D0) v
  change B*(∏i,(ν i.val).real {y|h i y≤D})≤(∏i,A*(1+(h i (v i)+D))^K)*Z at raw
  have fresh(i:{j//¬p j}):(ν i.val).real {y|h i y≤D}=d:=by
    let a:=liteStart q i.val.val
    let E:Set F.Ω:={z|sqrt 2*canonicalHeight F a z≤D}
    have me:MeasurableSet E:=measurableSet_le (measurable_const.mul ((F.block_measurable a).norm.div_const _)) measurable_const
    have H:=congrArg ENNReal.toReal ((hU i.val).measure_preimage me.nullMeasurableSet)
    exact H.trans ((HW a (litePos pos i.val.val)).2.2.1)
  simp_rw [fresh] at raw
  let card:=Fintype.card {i:Fin n//¬p i}
  change B*(∏_: {i:Fin n//¬p i},d)≤_ at raw
  simp only [Finset.prod_const,Finset.card_univ] at raw
  have H (i:{j//¬p j}):A*(1+(h i (v i)+D))^K≤w i*d:=(HW _ (litePos pos i.val.val)).2.2.2 _
  have Bnd:(∏i,A*(1+(h i (v i)+D))^K)≤(∏i,w i)*d^card:=by
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun (i:{j//¬p j}) _=>mul_nonneg a0.le
        (rpow_nonneg (by dsimp only [h,liteWeightedHeight];have:=liteHeightNonneg F (liteStart q i.val.val) (U i.val (v i));positivity) _)) (fun i _=>H i)
  apply (le_of_mul_le_mul_right ?_ (pow_pos dp card))
  exact (raw.trans (mul_le_mul_of_nonneg_right Bnd measureReal_nonneg)).trans_eq (by ring)
#print axioms clipped_sparse_weighted_density
end KiwiLean.R033