import KiwiLean.S0005.Occupation
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.MetricSpace.Thickening

/-! S0005. The trace of a continuous path is the support of its
occupation measure. Taking this compact set, with a default on
noncompact supports, is Borel for the Vietoris topology. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set TopologicalSpace Topology Metric Filter
set_option autoImplicit false

theorem support_occupation {w : ℝ → ℂ} (mw : Measurable w)
    (hw : ContinuousOn w (Icc 0 1)) :
    (occupation w : Measure ℂ).support = w '' Icc (0:ℝ) 1 := by
  rw [occupation,ProbabilityMeasure.toMeasure_map]
  apply Set.Subset.antisymm
  · have c := (isCompact_Icc.image_of_continuousOn hw).isClosed
    apply Measure.support_subset_of_isClosed c
    rw [mem_ae_map_iff mw.aemeasurable c.measurableSet]
    exact Filter.mem_of_superset (ae_restrict_mem measurableSet_Icc) (subset_preimage_image _ _)
  rintro _ ⟨t,ht,rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro U htU hU
  rw [Measure.map_apply mw hU.measurableSet]
  change 0 < (volume.restrict (Icc (0:ℝ) 1)) (w ⁻¹' U)
  rw [Measure.restrict_apply (hU.measurableSet.preimage mw)]
  obtain ⟨V,hV,d⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hw t ht (hU.mem_nhds htU))
  obtain ⟨G,sub,op,mem⟩ := _root_.mem_nhds_iff.mp hV
  have cl : t ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ht
  have p := IsOpen.measure_pos volume (op.inter isOpen_Ioo)
    (_root_.mem_closure_iff.mp cl G op mem)
  exact p.trans_le (measure_mono (fun _ x => ⟨d ⟨sub x.1,Ioo_subset_Icc_self x.2⟩,
    Ioo_subset_Icc_self x.2⟩))

abbrev Trace := NonemptyCompacts ℂ

namespace Trace

def supp (μ : PlaneLaw) := (μ : Measure ℂ).support

theorem hits {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {μ : PlaneLaw | (supp μ ∩ U).Nonempty} := by
  have e : {μ : PlaneLaw | (supp μ ∩ U).Nonempty} =
      {μ : PlaneLaw | 0 < (μ : Measure ℂ) U} := by
    ext μ
    constructor
    · rintro ⟨x,hx,hxu⟩
      exact (Measure.mem_support_iff_forall _).mp hx _ (hU.mem_nhds hxu)
    intro h
    rw [mem_ofPred_eq,inter_comm]
    exact Measure.nonempty_inter_support_of_pos h
  rw [e,isOpen_iff_mem_nhds]
  intro μ h
  exact eventually_lt_of_lt_liminf (lt_of_lt_of_le h
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_id (x := 𝓝 μ)) hU))

theorem inside_closed {F : Set ℂ} (hF : IsClosed F) :
    IsClosed {μ : PlaneLaw | supp μ ⊆ F} := by
  have e : {μ : PlaneLaw | supp μ ⊆ F}ᶜ = {μ : PlaneLaw | (supp μ ∩ Fᶜ).Nonempty} := by
    ext μ
    simp [Set.not_subset,Set.Nonempty]
  rw [←isOpen_compl_iff,e]
  exact hits hF.isOpen_compl

local instance : MeasurableSpace PlaneLaw := borel PlaneLaw
local instance : BorelSpace PlaneLaw := ⟨rfl⟩

theorem compact_support : MeasurableSet {μ : PlaneLaw | IsCompact (supp μ)} := by
  have e : {μ : PlaneLaw | IsCompact (supp μ)} =
      ⋃ n : ℕ, {μ | supp μ ⊆ closedBall (0:ℂ) n} := by
    ext μ
    rw [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro c
      obtain ⟨R,b⟩ := c.isBounded.subset_closedBall (0:ℂ)
      obtain ⟨n,l⟩ := exists_nat_ge R
      exact ⟨n,b.trans (closedBall_subset_closedBall l)⟩
    rintro ⟨n,b⟩
    exact (isCompact_closedBall (0:ℂ) (n:ℝ)).of_isClosed_subset Measure.isClosed_support b
  rw [e]
  exact MeasurableSet.iUnion (fun _ => (inside_closed isClosed_closedBall).measurableSet)

theorem inside_open {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {μ : PlaneLaw | IsCompact (supp μ) ∧ supp μ ⊆ U} := by
  have e : {μ : PlaneLaw | IsCompact (supp μ) ∧ supp μ ⊆ U} =
      {μ : PlaneLaw | IsCompact (supp μ)} ∩
        ⋃ n : ℕ, {μ | supp μ ⊆ (thickening (1 / (n+1:ℝ)) Uᶜ)ᶜ} := by
    ext μ
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iUnion]
    apply and_congr_right
    intro c
    constructor
    · intro sub
      obtain ⟨δ,p,l⟩ := c.exists_thickening_subset_open hU sub
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt p
      refine ⟨n,fun x hx tx => ?_⟩
      obtain ⟨y,hy,r⟩ := mem_thickening_iff.mp tx
      exact hy (l (mem_thickening_iff.mpr ⟨x,hx,by rw [dist_comm]; exact r.trans hn⟩))
    rintro ⟨n,b⟩ x hx
    by_contra hx'
    exact b hx (self_subset_thickening (by positivity) _ hx')
  rw [e]
  exact compact_support.inter (MeasurableSet.iUnion
    (fun _ => (inside_closed isOpen_thickening.isClosed_compl).measurableSet))

end Trace

open Trace

open Classical in
def traceDecoder (μ : PlaneLaw) : Trace :=
  if c : IsCompact (supp μ) then
    ⟨⟨supp μ,c⟩,Measure.nonempty_support (NeZero.ne _)⟩
  else {0}

theorem traceDecoder_occupation {w : ℝ → ℂ} (mw : Measurable w) (hw : ContinuousOn w (Icc 0 1)) :
    (traceDecoder (occupation w) : Set ℂ) = w '' Icc (0:ℝ) 1 := by
  have e : supp (occupation w) = w '' Icc (0:ℝ) 1 := support_occupation mw hw
  have c : IsCompact (supp (occupation w)) := e.symm ▸ isCompact_Icc.image_of_continuousOn hw
  rw [traceDecoder,dite_eq_left c]
  exact e

theorem measurable_traceDecoder :
    @Measurable _ _ (borel PlaneLaw) (borel Trace) traceDecoder := by
  let : MeasurableSpace PlaneLaw := borel PlaneLaw
  let : BorelSpace PlaneLaw := ⟨rfl⟩
  rw [NonemptyCompacts.isTopologicalBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨u,⟨fin,_,op⟩,rfl⟩
  let P (K : Set ℂ) := K ⊆ ⋃₀ u ∧ ∀ U ∈ u, (K ∩ U).Nonempty
  have e : {μ | P (traceDecoder μ)} =
      ({μ | IsCompact (supp μ) ∧ supp μ ⊆ ⋃₀ u} ∩
        ⋂ U ∈ u, {μ | (supp μ ∩ U).Nonempty}) ∪
      ({μ | IsCompact (supp μ)}ᶜ ∩ {μ : PlaneLaw | P {0}}) := by
    ext μ
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iInter,mem_compl_iff]
    by_cases c : IsCompact (supp μ)
    · rw [traceDecoder,dite_eq_left c]
      simp only [c,true_and,not_true,false_and,or_false]
      rfl
    rw [traceDecoder,dite_eq_right c]
    simp only [c,false_and,false_or,not_false_eq_true,true_and]
    rfl
  change MeasurableSet {μ | P (traceDecoder μ)}
  rw [e]
  have constant : MeasurableSet {μ : PlaneLaw | P {0}} := by
    by_cases h : P {0} <;> simp [h]
  exact ((inside_open (isOpen_sUnion op)).inter
    (fin.measurableSet_biInter (fun U h => (hits (op U h)).measurableSet))).union
    (compact_support.compl.inter constant)

theorem trace_of_occupation {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {W : ℝ → Ω → ℂ}
    (mw : ∀ ω, Measurable (fun t => W t ω))
    (hw : ∀ᵐ ω ∂μ, ContinuousOn (fun t => W t ω) (Icc 0 1))
    (h : ∃ D : Y → PlaneLaw, @Measurable _ _ _ (borel PlaneLaw) D ∧
      ∀ᵐ ω ∂μ, D (g ω) = occupation (fun t => W t ω)) :
    ∃ T : Y → Trace, @Measurable _ _ _ (borel Trace) T ∧
      ∀ᵐ ω ∂μ, (T (g ω) : Set ℂ) = (fun t => W t ω) '' Icc (0:ℝ) 1 := by
  obtain ⟨D,m,eq⟩ := h
  refine ⟨traceDecoder ∘ D,measurable_traceDecoder.comp m,?_⟩
  filter_upwards [hw,eq] with ω c d
  rw [Function.comp_apply,d,traceDecoder_occupation (mw ω) c]

#print axioms traceDecoder_occupation
#print axioms measurable_traceDecoder
#print axioms trace_of_occupation
end KiwiLean.S0005
