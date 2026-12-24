import KiwiLean.R033.PrefixOverlap
import KiwiLean.R033.MarkovOverlap
/-! Uniqueness of the full marked endpoint sequence from resampling.
The finite prefix minorant need NOT be a uniform lower bound for
each suffix: domination on a fixed positive mass of good suffixes suffices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory Topology
variable {X:Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem finite_prefix_component_no_singular (μ ν:Measure (ℕ→X))[IsFiniteMeasure μ][IsFiniteMeasure ν]
    [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop ν]
    {c:ℝ}(hc:0<c)
    (overlap:∀n:ℕ,∃R:Measure (Fin n→X),IsProbabilityMeasure R ∧
       ∀S:Set (Fin n→X),MeasurableSet S→c*R.real S≤μ.real (prefixProj n ⁻¹' S) ∧ c*R.real S≤ν.real (prefixProj n ⁻¹' S)):
    ¬μ ⟂ₘ ν:=by
  rintro ⟨s,ms,hμ,hν⟩
  obtain ⟨R0,prob,dom⟩:=overlap 0
  let _ : IsProbabilityMeasure R0:=prob
  have full:=dom univ MeasurableSet.univ
  simp only [Set.preimage_univ,probReal_univ,mul_one] at full
  have large(P:Measure (ℕ→X))[IsFiniteMeasure P][Measure.InnerRegularCompactLTTop P]
      (U:Set (ℕ→X))(me:MeasurableSet U)(all:P U=P univ)(h:c≤P.real univ):
      ∃A⊆U,IsCompact A ∧ P.real univ-c/2<P.real A:=by
    let a:=P.real univ-c/2
    have ap:0≤a:=by dsimp only [a];linarith
    have lt:a<P.real U:=by change a<(P U).toReal;rw [all];change _<P.real univ;dsimp only [a];linarith
    have near:=me.exists_lt_isCompact_of_ne_top (μ:=P) (measure_ne_top P _) ((ENNReal.ofReal_lt_iff_lt_toReal ap (measure_ne_top P _)).mpr lt)
    obtain ⟨A,sub,comp,p⟩:=near
    refine ⟨A,sub,comp,?_⟩
    change a<(P A).toReal
    simpa only [ENNReal.toReal_ofReal ap] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P A)).mpr p
  have u:μ sᶜ=μ univ:=by rw [measure_compl ms (measure_ne_top μ s),hμ,tsub_zero]
  have v:ν s=ν univ:=by simpa only [compl_compl] using (show ν sᶜᶜ=ν univ by rw [measure_compl ms.compl (measure_ne_top ν _),hν,tsub_zero])
  obtain ⟨A,au,ca,am⟩:=large μ sᶜ ms.compl u full.1
  obtain ⟨B,bu,cb,bm⟩:=large ν s ms v full.2
  obtain ⟨n,d⟩:=compact_disjoint_prefix ca cb (Set.disjoint_left.mpr (fun x ha hb=>(au ha) (bu hb)))
  let V:=prefixProj n '' A
  have mv:MeasurableSet V:=(ca.image (prefixProj_cont n)).isClosed.measurableSet
  have mp:Measurable (prefixProj (X:=X) n):=(prefixProj_cont n).measurable
  obtain ⟨R,p,h⟩:=overlap n
  let _ : IsProbabilityMeasure R:=p
  have L:μ.real A≤μ.real (prefixProj n ⁻¹' V):=measureReal_mono (fun x hx=>⟨x,hx,rfl⟩)
  have D:ν.real B≤ν.real (prefixProj n ⁻¹' Vᶜ):=measureReal_mono (fun x hx ha=>Set.disjoint_left.mp d ha ⟨x,hx,rfl⟩)
  have P:=(h Vᶜ mv.compl).1
  have Q:=(h V mv).2
  rw [Set.preimage_compl,measureReal_compl (mp mv)] at P D
  rw [probReal_compl_eq_one_sub mv] at P
  nlinarith only [P,Q,L,D,am,bm]

theorem halfline_resampling_uniqueness {ι:Type} (K:ι→Kernel (ℕ→X) (ℕ→X))[∀i,IsMarkovKernel (K i)]
    (μ ν:Measure (ℕ→X))[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (u:∀i,K i ∘ₘ μ=μ)(v:∀i,K i ∘ₘ ν=ν)
    (minor:∀(σ τ:Measure (ℕ→X)),σ≤μ→τ≤ν→σ≠0→τ≠0→(∀i,K i ∘ₘ σ=σ)→(∀i,K i ∘ₘ τ=τ)→
      Measure.InnerRegularCompactLTTop σ ∧ Measure.InnerRegularCompactLTTop τ ∧
      ∃c:ℝ,0<c ∧ ∀n,∃R:Measure (Fin n→X),IsProbabilityMeasure R ∧ ∀B:Set (Fin n→X),MeasurableSet B→
         c*R.real B≤σ.real (prefixProj n ⁻¹' B) ∧ c*R.real B≤τ.real (prefixProj n ⁻¹' B)):μ=ν:=by
  apply dlr_dominated_overlap_unique K μ ν u v
  intro σ τ su tv s0 t0 sm tm
  obtain ⟨Is,It,c,cp,M⟩:=minor σ τ su tv s0 t0 sm tm
  let _ : IsFiniteMeasure σ:=isFiniteMeasure_of_le μ su
  let _ : IsFiniteMeasure τ:=isFiniteMeasure_of_le ν tv
  let _ : Measure.InnerRegularCompactLTTop σ:=Is
  let _ : Measure.InnerRegularCompactLTTop τ:=It
  exact finite_prefix_component_no_singular σ τ cp M
#print axioms halfline_resampling_uniqueness
end KiwiLean.R033
