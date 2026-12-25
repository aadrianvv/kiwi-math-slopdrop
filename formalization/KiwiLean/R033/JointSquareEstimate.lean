import KiwiLean.R033.ClippedPairedDensity
import KiwiLean.R033.SparseDensityPower
import KiwiLean.R033.MarkHolder
/-! Squared posterior price for arbitrary joint rare sets, under a given
verified physical sparse density. The outer application uses the actual
unconditional physical weight, not an affine model for it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem joint_square_estimate (F:FBM.{0} (1/2))(chain:WindowChainInput)(W:ℝ→F.Ω→ℝ)
    (mw:∀a,0<a→Measurable (W a) ∧ ∀z,0≤W a z)
    (hm:∀j:ℕ,∃C:ℝ,0<C ∧ ∀a:ℝ,0<a→Integrable (fun z=>W a z^j) F.μ ∧ (∫z,W a z^j ∂F.μ)≤C)
    (dom:ClippedOneDom F W):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y]{a b:ℝ}(ap:0<a)(bp:0<b),2*a≤b→
      ∀(n:ℕ)(R:PathLaw (windowKernel (cutDyad a b n) b))(d:Fin n→Prop)[DecidablePred d]
      (S:Set ℝ),S.Nonempty→(∀x∈S,a≤exp x ∧ exp x≤b)→
      ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
      ∀(ν:{i//¬d i}→Measure Y)[∀i,IsProbabilityMeasure (ν i)](u:{i//¬d i}→Y→F.Ω×F.Ω),
      (∀i,MeasurePreserving (u i) (ν i) (F.μ.prod F.μ))→
      ∀E:Set ({i//¬d i}→Y),MeasurableSet E→
      let V:=Measure.pi ν
      let L:=(Measure.pi (fun _:Subtype d=>F.μ)).prod R.μ
      let A:=doubleSection (pairedReads u)
        (selectedKacWindow F ap bp n R d S k) (selectedKacWindow F ap bp n R d S h)
      ((V.prod (L.prod L)).real (A∩Prod.fst ⁻¹' E)/(V.prod (L.prod L)).real A)^2≤
         V.real E*C^(Fintype.card {i//¬d i}):=by
  obtain ⟨K,kp,allI⟩:=hm 2
  refine ⟨K^2,sq_pos_of_pos kp,?_⟩
  intro Y mY a b ap bp cap n R d dd S ne range k h ck ch hk hh ν νp u U E me
  let V:=Measure.pi ν
  let L:=(Measure.pi (fun _:Subtype d=>F.μ)).prod R.μ
  let A:=doubleSection (pairedReads u) (selectedKacWindow F ap bp n R d S k) (selectedKacWindow F ap bp n R d S h)
  let g:=fun (i:{j//¬d j})(y:Y)=>W (liteStart a i.val.val) (u i y).1*W (liteStart a i.val.val) (u i y).2
  have lp(i:{j//¬d j}):0<liteStart a i.val.val:=litePos ap _
  have mg(i):Measurable (g i):=((mw _ (lp i)).1.comp (U i).measurable.fst).mul ((mw _ (lp i)).1.comp (U i).measurable.snd)
  have J(i:{j//¬d j}):Integrable (fun y=>g i y^2) (ν i) ∧ (∫y,g i y^2 ∂ν i)=(∫w,W (liteStart a i.val.val) w^2 ∂F.μ)^2:=by
    let a':=liteStart a i.val.val
    have I:Integrable (fun w=>(W a' w)^(2:ℝ)) F.μ:=by simpa only [Real.rpow_two] using (allI _ (lp i)).1
    simpa only [Real.rpow_two,g,a'] using both_channel_density_power F.μ (ν i) (u i) (U i) (mw _ (lp i)).1 (mw _ (lp i)).2 I
  have full:=pairedReads_law ν (fun _=>F.μ) u U
  have ma:MeasurableSet A:=doubleSection_meas full.measurable
      (selectedKacWindow_law F chain ap bp n R d S ne k ck).1
      (selectedKacWindow_law F chain ap bp n R d S ne h ch).1
  let Z:=(V.prod (L.prod L)).real A
  change (_/Z)^2≤_
  by_cases z:Z=0
  · rw [z,div_zero,zero_pow (by decide : 2≠0)]
    exact mul_nonneg measureReal_nonneg (pow_nonneg (sq_nonneg _) _)
  have D(y): (L.prod L).real (Prod.mk y ⁻¹' A)≤Z*∏i,g i (y i):=
    physical_paired_density F chain W (fun s sp=>(mw s sp).2) dom ap bp cap n R d S ne range k h ck ch hk hh ν u U y
  have B:=conditional_prefix_squared ν (L.prod L) g mg (fun i=>(J i).1) ma (lt_of_le_of_ne measureReal_nonneg (Ne.symm z)) D me
  apply B.trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  calc (∏i,∫y,g i y^2 ∂ν i) ≤ ∏_i:{j//¬d j},K^2:=by
         apply Finset.prod_le_prod₀
         · intro i _;exact integral_nonneg (fun _=>sq_nonneg _)
         · intro i _;rw [(J i).2]
           exact pow_le_pow_left₀ (integral_nonneg (fun _=>sq_nonneg _)) (allI _ (lp i)).2 2
       _ = _ :=by simp
#print axioms joint_square_estimate
end KiwiLean.R033
