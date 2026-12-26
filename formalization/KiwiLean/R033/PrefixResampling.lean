import KiwiLean.R033.FiniteSectionFubini
import Mathlib.Probability.Kernel.Composition.MeasureComp
/-! Genuine ordinary-noise prefix resampling with accept/reject, including
suffixes with a zero admissible-prefix probability. Stationarity gives
a weighted balance identity. On good suffixes the identical small factor
in BOTH proposed-acceptance bounds cancels: no conditioning on a
zero-mass event, disintegration, or completed tail sigma field is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory ProbabilityTheory
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
def prefixCandidate (z:(X×Y)×X):X×Y:=(z.2,z.1.2)
theorem prefixCandidate_meas:Measurable (prefixCandidate (X:=X) (Y:=Y)):=
  measurable_snd.prodMk (measurable_snd.comp measurable_fst)
def prefixUpdate (A:Set (X×Y)) (z:(X×Y)×X):X×Y:=by
  classical
  exact if prefixCandidate z∈A then prefixCandidate z else z.1
theorem prefixUpdate_meas {A:Set (X×Y)}(ma:MeasurableSet A):Measurable (prefixUpdate A):=by
  classical
  exact Measurable.ite (prefixCandidate_meas ma) prefixCandidate_meas measurable_fst

def prefixUpdateKernel (γ:Measure X)(A:Set (X×Y)):Kernel (X×Y) (X×Y):=
  ((Kernel.id:Kernel (X×Y) (X×Y)).prod (Kernel.const (X×Y) γ)).map (prefixUpdate A)
theorem prefixKernel_realization (P:Measure (X×Y))(γ:Measure X) [IsFiniteMeasure P] [IsProbabilityMeasure γ]
    {A:Set (X×Y)}(ma:MeasurableSet A):
    (prefixUpdateKernel γ A) ∘ₘ P=(P.prod γ).map (prefixUpdate A):=by
  unfold prefixUpdateKernel
  rw [←Measure.map_comp P _ (prefixUpdate_meas ma),←Measure.compProd_eq_comp_prod,Measure.compProd_const]

theorem prefix_accept_balance (P:Measure (X×Y))(γ:Measure X)[IsFiniteMeasure P][IsProbabilityMeasure γ]
    {A S:Set (X×Y)}(ma:MeasurableSet A)(ms:MeasurableSet S)(inv:(prefixUpdateKernel γ A) ∘ₘ P=P):
    let Q:=P.prod γ
    let a:=prefixCandidate ⁻¹' A
    Q.real (a ∩ prefixCandidate ⁻¹' S)= Q.real (a ∩ Prod.fst ⁻¹' S):=by
  classical
  let Q:=P.prod γ
  let a:=prefixCandidate ⁻¹' A
  let r:=aᶜ∩Prod.fst ⁻¹' S
  have mr:MeasurableSet r:=(prefixCandidate_meas ma).compl.inter (measurable_fst ms)
  have old:Prod.fst ⁻¹' S=(a ∩ Prod.fst ⁻¹' S) ∪ r:=by ext z;simp only [r,mem_preimage,mem_union,mem_inter_iff,mem_compl_iff];tauto
  have new:(prefixUpdate A) ⁻¹' S=(a ∩ prefixCandidate ⁻¹' S) ∪ r:=by
    ext z
    by_cases h:prefixCandidate z∈A <;>simp [a,r,prefixUpdate,h]
  have no(C:Set ((X×Y)×X)):Disjoint (a∩C) r:=Set.disjoint_left.mpr (fun z hz h=>h.1 hz.1)
  have mp:MeasurePreserving (prefixUpdate A) Q P:=⟨prefixUpdate_meas ma,(prefixKernel_realization P γ ma).symm.trans inv⟩
  have equality:Q.real (prefixUpdate A ⁻¹' S)=Q.real (Prod.fst ⁻¹' S):=
    (congrArg ENNReal.toReal (mp.measure_preimage ms.nullMeasurableSet)).trans
      (congrArg ENNReal.toReal ((measurePreserving_fst (μ:=P) (ν:=γ)).measure_preimage ms.nullMeasurableSet)).symm
  rw [new,old,measureReal_union (no _) mr,measureReal_union (no _) mr] at equality
  exact add_right_cancel equality

theorem prefix_good_overlap (P:Measure (X×Y))(γ:Measure X)[IsFiniteMeasure P][IsProbabilityMeasure γ]
    {A:Set (X×Y)}{B:Set X}{G:Set Y}(ma:MeasurableSet A)(mb:MeasurableSet B)(mg:MeasurableSet G)
    (inv:(prefixUpdateKernel γ A) ∘ₘ P=P){lo hi:ℝ}(h0:0≤hi)
    (lower:∀y∈G,lo≤γ.real {u| (u,y)∈A ∧ u∈B})
    (upper:∀y∈G,γ.real {u| (u,y)∈A}≤hi):
    lo*P.real (Prod.snd ⁻¹' G) ≤ hi*P.real (Prod.fst ⁻¹' B):=by
  classical
  let a:=prefixCandidate ⁻¹' A
  let J:=a∩prefixCandidate ⁻¹' (B ×ˢ G)
  let T:=a∩Prod.fst ⁻¹' (B ×ˢ G)
  let Q:=P.prod γ
  have mJ:MeasurableSet J:=(prefixCandidate_meas ma).inter (prefixCandidate_meas (mb.prod mg))
  have mT:MeasurableSet T:=(prefixCandidate_meas ma).inter (measurable_fst (mb.prod mg))
  have j:J∩Prod.fst ⁻¹' (Prod.snd ⁻¹' G)=J:=Set.inter_eq_left.mpr (fun _ z=>z.2.2)
  have t:T∩Prod.fst ⁻¹' (B ×ˢ G)=T:=Set.inter_eq_left.mpr (fun _ z=>z.2)
  have hJ:=finite_section_fubini P γ mJ (measurable_snd mg)
  have hT:=finite_section_fubini P γ mT (mb.prod mg)
  rw [j] at hJ;rw [t] at hT
  have q:Q.real J=Q.real T:=prefix_accept_balance P γ ma (mb.prod mg) inv
  have ii(C:Set ((X×Y)×X))(mC:MeasurableSet C):Integrable (fun x:X×Y=>γ.real (Prod.mk x ⁻¹' C)) P:=by
    have m:Measurable (fun x:X×Y=>γ.real (Prod.mk x ⁻¹' C)):=(measurable_measure_prodMk_left mC).ennreal_toReal
    apply Integrable.mono' (integrable_const (1:ℝ)) m.aestronglyMeasurable
    exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg];exact measureReal_le_one
  have l:lo*P.real (Prod.snd ⁻¹' G)≤Q.real J:=by
    rw [hJ,mul_comm lo]
    have z:=setIntegral_mono_on (μ:=P) (s:=Prod.snd ⁻¹' G) (f:=fun _=>lo) (g:=fun x=>γ.real (Prod.mk x ⁻¹' J))
      (integrable_const lo).integrableOn (ii J mJ).integrableOn (measurable_snd mg) (fun x hx=>by
        have eq:(Prod.mk x ⁻¹' J)={u|(u,x.2)∈A ∧ u∈B}:=by ext u;change ((u,x.2)∈A ∧ u∈B ∧ x.2∈G) ↔ _;exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,hx⟩⟩
        rw [eq];exact lower x.2 hx)
    simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] using z
  have r:Q.real T≤hi*P.real (B ×ˢ G):=by
    rw [hT,mul_comm hi]
    have z:=setIntegral_mono_on (μ:=P) (s:=B ×ˢ G) (f:=fun x=>γ.real (Prod.mk x ⁻¹' T)) (g:=fun _=>hi)
      (ii T mT).integrableOn (integrable_const hi).integrableOn (mb.prod mg) (fun x hx=>by
        have eq:(Prod.mk x ⁻¹' T)={u|(u,x.2)∈A}:=by ext u;change ((u,x.2)∈A ∧ x∈B ×ˢ G) ↔ _;exact ⟨And.left,fun h=>⟨h,hx⟩⟩
        rw [eq];exact upper x.2 hx.2)
    simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] using z
  exact ((l.trans_eq q).trans r).trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hx=>hx.1)) h0)
#print axioms prefixKernel_realization
#print axioms prefix_good_overlap
end KiwiLean.R033
