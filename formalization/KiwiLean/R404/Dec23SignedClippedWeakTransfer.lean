import KiwiLean.R404.Dec23SignedMomentTransfer
import KiwiLean.R404.Dec23SignedWeightedMeasures
/-! Ordinary physical many-point information in the whole plane fixes the
same limit for every clipped size-biased law, not merely its moments. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem signed_clipped_weak_of_tag_comparison {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)(K:ℝ){A c:ℝ}(A0:0≤A)(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(camia:CamiaWholePlaneMultipoints)
    (arms:∀ᶠ n in l,radiusPrice (p n) (R n) K A ∧ radiusPrice critical (R n) K A)
    (tags:∀{m:ℕ},0<m→∀y:Fin m→ℝ×ℝ,Injective (Fin.cons (0:ℝ×ℝ) y)→
        Tendsto (fun n=>|sampledTagMass (p n) (R n) y-sampledTagMass critical (R n) y|) l (𝓝 0)):
    ∃v:FiniteMeasure ℝ,Tendsto (fun n=>signedWeightedLaw (p n) (R n) K) l (𝓝 v) ∧
        Tendsto (fun r:ℝ=>camiaWeightedLaw r K) atTop (𝓝 v):=by
  let laws:=fun b:Bool=>if b then p else fun _:ι=>critical
  let μ:=fun b n=>signedWeightedLaw (laws b n) (R n) K
  let B:=latticeVolumeMomentConstant A*(euclideanCutoffBoxScale K)^volumeExponent
  have Bp:0<B:=mul_pos (latticeVolumeMomentConstant_pos A) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  have prices (b:Bool):∀ᶠ n in l,radiusPrice (laws b n) (R n) K A:=by
    cases b
    · exact arms.mono fun _ h=>h.2
    · exact arms.mono fun _ h=>h.1
  have facts (b:Bool):∀ᶠ n in l,FactorialMomentBudget (μ b n:Measure ℝ) B:=by
    filter_upwards [inf.eventually (eventually_ge_atTop (1:ℝ)),prices b] with n r1 cap
    exact signed_factorial_range (laws b n) r1 A0 cap
  have moments (j:ℕ):∃a:ℝ,∀b:Bool,Tendsto (fun n=>∫x,x^j ∂(μ b n:Measure ℝ)) l (𝓝 a):=by
    have mp:0<j+1:=Nat.succ_pos _
    obtain ⟨a,L⟩:=camia_critical_clipped_moment hc disk camia K mp
    have C:=L.comp inf
    have V:=signed_clipped_moment_change inf p (fun _=>critical) K mp A0 arms (tags mp)
    refine ⟨a,?_⟩
    intro b
    cases b
    · refine C.congr' ?_
      filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
      exact (signedWeighted_pow critical rp K j).symm
    · have H:=V.add C
      rw [zero_add] at H
      refine H.congr' ?_
      filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
      change (R n)^armExponent*((∫w,clippedSiteVolume (R n) K w^(j+1) ∂siteLaw (p n))-_)
         +_=∫x,x^j ∂(signedWeightedLaw (p n) (R n) K:Measure ℝ)
      rw [signedWeighted_pow _ rp]
      dsimp only [Function.comp_apply]
      ring
  obtain ⟨v,_,H⟩:=weak_tendsto_of_common_factorial_moments l μ Bp facts moments
  obtain ⟨w,W⟩:=camiaWeighted_weak hc disk camia K
  have same:Tendsto (fun n=>camiaWeightedLaw (R n) K) l (𝓝 v):=by
    simpa only [μ,laws,Bool.false_eq_true,ite_false,signed_critical_measure] using H false
  have eq:v=w:=tendsto_nhds_unique same (W.comp inf)
  exact ⟨v,H true,eq ▸ W⟩

#print axioms signed_clipped_weak_of_tag_comparison
end KiwiLean.R404.Triangular.RecordCross
