import KiwiLean.R033.ClippedPairedDensity
import KiwiLean.R033.SparseDensityPower
import KiwiLean.R033.WindowChainBridge
import KiwiLean.R033.SectionFacade
import KiwiLean.R033.SparseWeightReady
import KiwiLean.R033.MarkHolder
/-! Unconditional, uniform near-linear probability price for ANY set of
original marked blocks under simultaneous two-sign physical window
survival.  The marked rows can be nonidentical and can each observe the
original raw coefficients and both Brownian noises.  Neither conditional
independence nor an asymptotic source theorem is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem physical_multiple_levels (F:FBM.{0} (1/2)){p q:ℝ}(conj:p.HolderConjugate q):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y]{a b:ℝ}(ap:0<a)(bp:0<b),2*a≤b→
      ∀(n:ℕ)(R:PathLaw (windowKernel (cutDyad a b n) b))(d:Fin n→Prop)[DecidablePred d]
      (S:Set ℝ),S.Nonempty→(∀x∈S,a≤exp x ∧ exp x≤b)→
      ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
      ∀(ν:{i//¬d i}→Measure Y)[∀i,IsProbabilityMeasure (ν i)](u:{i//¬d i}→Y→F.Ω×F.Ω),
      (∀i,MeasurePreserving (u i) (ν i) (F.μ.prod F.μ))→
      ∀E:({i//¬d i})→Set Y,(∀i,MeasurableSet (E i))→
      let V:=Measure.pi ν
      let L:=(Measure.pi (fun _:Subtype d=>F.μ)).prod R.μ
      let A:=doubleSection (pairedReads u)
        (selectedKacWindow F ap bp n R d S k) (selectedKacWindow F ap bp n R d S h)
      (V.prod (L.prod L)).real (A∩Prod.fst ⁻¹' (Set.pi univ E))/(V.prod (L.prod L)).real A≤
        ∏i,C*((ν i).real (E i))^(1/p):=by
  obtain ⟨W,mw,hm,dom⟩:=true_clipped_one_density F window_chain_ready (light_section_rates (by norm_num)) (sparse_weight_ready F)
  obtain ⟨K,kp,allI⟩:=all_orders_real_density F.μ W (fun a ap=>(mw a ap).1) (fun a ap=>(mw a ap).2) hm conj.right_pos.le
  let C:=(K^2)^(1/q)
  have cp:0<C:=rpow_pos_of_pos (sq_pos_of_pos kp) _
  refine ⟨C,cp,?_⟩
  intro Y mY a b ap bp cap n R d dd S ne range k h ck ch hk hh ν νp u U E me
  let V:=Measure.pi ν
  let L:=(Measure.pi (fun _:Subtype d=>F.μ)).prod R.μ
  let A:=doubleSection (pairedReads u) (selectedKacWindow F ap bp n R d S k) (selectedKacWindow F ap bp n R d S h)
  let g:=fun (i:{j//¬d j})(y:Y)=>W (liteStart a i.val.val) (u i y).1*W (liteStart a i.val.val) (u i y).2
  have lp(i:{j//¬d j}):0<liteStart a i.val.val:=litePos ap _
  have mg(i):Measurable (g i):=((mw _ (lp i)).1.comp (U i).measurable.fst).mul ((mw _ (lp i)).1.comp (U i).measurable.snd)
  have gn(i)(y:Y):0≤g i y:=mul_nonneg ((mw _ (lp i)).2 _) ((mw _ (lp i)).2 _)
  have J(i):=both_channel_density_power F.μ (ν i) (u i) (U i) (mw _ (lp i)).1 (mw _ (lp i)).2 (allI _ (lp i)).1
  have full:=pairedReads_law ν (fun _=>F.μ) u U
  have ma:MeasurableSet A:=doubleSection_meas full.measurable
      (selectedKacWindow_law F window_chain_ready ap bp n R d S ne k ck).1
      (selectedKacWindow_law F window_chain_ready ap bp n R d S ne h ch).1
  have d0:(0:ℝ)≤1/q:=one_div_nonneg.mpr conj.right_pos.le
  have small(i): (∫y,(g i y)^q ∂ν i)^(1/q)≤C:=by
    rw [(J i).2]
    apply Real.rpow_le_rpow (sq_nonneg _) _ d0
    exact pow_le_pow_left₀ (integral_nonneg (fun _=>Real.rpow_nonneg ((mw _ (lp i)).2 _) _)) (allI _ (lp i)).2 2
  let Z:=(V.prod (L.prod L)).real A
  change _/Z≤_
  by_cases z:Z=0
  · rw [z,div_zero];exact Finset.prod_nonneg (fun i _=>mul_nonneg cp.le (rpow_nonneg measureReal_nonneg _))
  have zp:0<Z:=lt_of_le_of_ne measureReal_nonneg (Ne.symm z)
  have D(y): (L.prod L).real (Prod.mk y ⁻¹' A)≤Z*∏i,g i (y i):=
    physical_paired_density F window_chain_ready W (fun s sp=>(mw s sp).2) dom ap bp cap n R d S ne range k h ck ch hk hh ν u U y
  have M:=restricted_product_holder ν (L.prod L) conj g mg gn (fun i=>(J i).1) ma Z zp D E me
  apply M.trans
  apply Finset.prod_le_prod₀
  · intro i _;exact mul_nonneg (rpow_nonneg measureReal_nonneg _) (rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (gn i _) _)) _)
  · intro i _;exact (mul_le_mul_of_nonneg_left (small i) (rpow_nonneg measureReal_nonneg _)).trans_eq (mul_comm ..)
#print axioms physical_multiple_levels
end KiwiLean.R033
