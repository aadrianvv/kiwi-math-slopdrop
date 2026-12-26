import KiwiLean.R404.Dec25CorridorAnnularMass

/-! A same-sample finite read vector controls every acceptance program,
uniformly over that program. A two-scale approximation therefore
transfers limiting probabilities without postulating any coupling
between different microscopic meshes. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology Classical BigOperators

theorem finite_panel_bad {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω)[IsFiniteMeasure μ](A B:I→Set Ω):
    μ.real {z| (fun i=>decide (z∈A i))≠(fun i=>decide (z∈B i))}
       ≤∑i,μ.real (errors (A i) (B i)):=by
  refine (measureReal_mono (s₂:=⋃i,errors (A i) (B i)) ?_).trans (measureReal_iUnion_fintype_le _)
  intro x diff
  by_contra hb
  apply diff
  funext i
  have no:x∉errors (A i) (B i):=fun hi=>hb (mem_iUnion.mpr ⟨i,hi⟩)
  apply Bool.decide_congr
  simp only [errors,mem_union,Set.mem_sdiff] at no
  tauto

theorem finite_panel_probability {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω)[IsFiniteMeasure μ](A B:I→Set Ω)(accept:(I→Bool)→Prop):
    dist (μ.real {z|accept (fun i=>decide (z∈A i))})
      (μ.real {z|accept (fun i=>decide (z∈B i))}) ≤
       ∑i,μ.real (errors (A i) (B i)):=by
  apply (dist_mass_le_errors μ _ _).trans
  refine (measureReal_mono (s₂:={z| (fun i=>decide (z∈A i))≠(fun i=>decide (z∈B i))}) ?_).trans
    (finite_panel_bad μ A B)
  intro x hx same
  change (accept (fun i=>decide (x∈A i)) ∧ ¬accept (fun i=>decide (x∈B i))) ∨
    (accept (fun i=>decide (x∈B i)) ∧ ¬accept (fun i=>decide (x∈A i))) at hx
  rw [same] at hx
  tauto

theorem scalar_limit_of_cofinal_approx (x:ℕ→ℝ)(y:ℕ→ℕ→ℝ)
    (existsLimit:∀ᶠ m:ℕ in atTop,∃p:ℝ,Tendsto (y m) atTop (𝓝 p))
    (near:∀ε:ℝ,0<ε→∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,dist (x n) (y m n)≤ε):
    ∃p:ℝ,Tendsto x atTop (𝓝 p):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  have small:0<ε/5:=by linarith
  obtain ⟨m,⟨p,hp⟩,close⟩:=(existsLimit.and (near _ small)).exists
  obtain ⟨N,hN⟩:=eventually_atTop.mp (close.and (Metric.tendsto_nhds.mp hp _ small))
  refine ⟨N,fun a ha b hb=>?_⟩
  have h₁:=dist_triangle (x a) (y m a) p
  have h₂:=dist_triangle (x b) (y m b) p
  have h₃:=dist_triangle_right (x a) (x b) p
  have aa:=hN a ha;have bb:=hN b hb
  linarith only [h₁,h₂,h₃,aa.1,aa.2,bb.1,bb.2,pos]

#print axioms finite_panel_bad
#print axioms finite_panel_probability
#print axioms scalar_limit_of_cofinal_approx
end KiwiLean.R404.GPSRoom
end
