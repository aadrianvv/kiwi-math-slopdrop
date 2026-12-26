import KiwiLean.R033.SechGridPrice
/-! Passage from the uniform finite-grid price to arbitrary countable
and complete continuous unit tests, without a mesh/probability limit
interchange depending on the cutoff window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem finite_test_limit {Ω ι:Type} [MeasurableSpace Ω] [Countable ι] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {X:ι→Ω→ℝ} (mX:∀i,Measurable (X i)) (b:ι→ℝ):
    Tendsto (fun s:Finset ι=>Orthant (fun ω (i:s)=>X i ω) μ (fun i:s=>b i))
      atTop (𝓝 (μ.real {ω|∀i,X i ω≤b i})):=by
  classical
  let A (s:Finset ι):={ω|∀i:s,X i ω≤b i}
  have me (s:Finset ι):MeasurableSet (A s):=by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun i=>measurableSet_le (mX i) measurable_const
  have dec:Antitone A:=fun _ _ h _ hw i=>hw ⟨i,h i.2⟩
  have I:(⋂s,A s)={ω|∀i,X i ω≤b i}:=by
    ext ω;rw [mem_iInter];exact ⟨fun h i=>h {i} ⟨i,by simp⟩,fun h _ i=>h i⟩
  have L:=tendsto_measure_iInter_atTop (fun s=>(me s).nullMeasurableSet) dec ⟨∅,measure_ne_top μ _⟩
  rw [I] at L
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp L
theorem bounded_negative_countable (L:PathLaw stationary):
    ∃p:ℝ,0 < p ∧ p≤1 ∧ ∀ {a b:ℝ},0 < a →2*a≤b→∀(Q:PathLaw (windowKernel a b))
    {ι:Type} [Countable ι] (u:ℝ) (t:ι→ℝ), (∀i,t i∈Icc u (u+1))→
    (∀i,a≤exp (t i) ∧ exp (t i)≤b)→p≤Q.μ.real {ω|∀i,Q.X (t i) ω≤ -(1:ℝ)}:=by
  obtain ⟨p,hp,H⟩:=finite_white_negative_unit L
  refine ⟨min p 1,lt_min hp zero_lt_one,min_le_right _ _,?_⟩
  intro a b ha hab Q ι _ u t loc band
  apply ge_of_tendsto (finite_test_limit (μ:=Q.μ) (fun i=>Q.meas (t i)) (fun _=>-(1:ℝ)))
  apply Eventually.of_forall;intro s
  classical
  by_cases q:s.Nonempty
  · let :Nonempty (↥s):=⟨⟨q.choose,q.choose_spec⟩⟩
    exact (min_le_left _ _).trans (H ha hab Q u (fun i:s=>t i) (fun i=>loc i) (fun i=>band i))
  · have em:s=∅:=Finset.not_nonempty_iff_eq_empty.mp q
    subst s
    have I:{ω| (fun i:(↥(∅:Finset ι))=>Q.X (t i) ω)≤(fun _=>-(1:ℝ))}=univ:=by
      ext ω;simp
    simpa only [Orthant,I,probReal_univ] using (min_le_right p 1)
theorem bounded_negative_unit (L:PathLaw stationary):
    ∃p:ℝ,0 < p ∧ p≤1 ∧ ∀ {a b u:ℝ},0 < a →2*a≤b→∀(Q:PathLaw (windowKernel a b)),
    a≤exp u→exp (u+1)≤b→p≤Q.μ.real (below Q.X (Icc u (u+1)) (fun _=>-(1:ℝ))):=by
  obtain ⟨p,hp,h1,H⟩:=bounded_negative_countable L
  refine ⟨p,hp,h1,?_⟩
  intro a b u ha hab Q lo hi
  let s:=Icc u (u+1)
  have ne:s.Nonempty:=Set.nonempty_Icc.mpr (by linarith)
  let := ne.to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥s)
  have P:=H ha hab Q u (fun i:ℕ=>(z i:ℝ)) (fun i=>(z i).2) (fun i=>⟨lo.trans (exp_le_exp.mpr (z i).2.1),(exp_le_exp.mpr (z i).2.2).trans hi⟩)
  apply P.trans (measureReal_mono ?_);intro ω h x hx
  exact hz.induction_on (p:=fun v=>Q.X v ω≤-(1:ℝ)) ⟨x,hx⟩
    (isClosed_le ((Q.cont ω).comp continuous_subtype_val) continuous_const) h
#print axioms bounded_negative_countable
#print axioms bounded_negative_unit
end KiwiLean.R033
