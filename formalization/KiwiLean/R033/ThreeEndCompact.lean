import KiwiLean.R033.ThreeEndMoments
import KiwiLean.R033.SignedCompactBudget
/-! Genuine finite iid three-replica coefficient word. Uses a single
second-moment normalization for raw marginals; there is no conditional
independence claim. Any selected ordering of the same word is allowed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem three_end_compact {Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(X:Y→ℕ→ℝ)(raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    {A B:Set Y}(ma:MeasurableSet A)(mb:MeasurableSet B)(h n:ℕ){C:ℝ}(cp:0≤C)
    (l:∀i:ℕ,i<h→(∫y in A,|X y i| ∂W)/W.real A≤C)
    (r:∀i:ℕ,i<h→(∫y in B,|X y i| ∂W)/W.real B≤C)
    (u:ℕ→(Fin 3→Y)→ℝ)(eq:∀i:ℕ,i<n+1→∃j:Fin (n+1),∀z,u i z=wholeEndRead X n h z j)
    {ρ:ℝ}(bp:0≤ρ)(br:ρ<1)(m:ℕ):
    let V:=Measure.pi fun _:Fin 3=>W
    let E:=endsEvent A B
    (∫z in E,compactRemainder (fun i=>u i z) m (n+1) ρ ∂V)/V.real E≤max C (∫x,|x| ∂ν)*ρ^m/(1-ρ):=by
  let V:=Measure.pi fun _:Fin 3=>W
  let D:ℝ:=∫x,|x| ∂ν
  have d0:0≤D:=integral_nonneg (fun _=>abs_nonneg _)
  have mid(j:ℕ):(∫y,|X y j| ∂W)≤D:=
    (((measurePreserving_eval_infinitePi (fun _:ℕ=>ν) j).comp raw).hasLaw.integral_comp
        (f:=fun x:ℝ=>|x|) continuous_abs.measurable.aestronglyMeasurable).le
  have F:=whole_end_iid W ν X raw n h
  have J(i:ℕ)(im:i<n+1):Integrable (u i) V:=by
    obtain ⟨j,e⟩:=eq i im
    have q:u i=fun z=>wholeEndRead X n h z j:=funext e
    rw [q]
    exact ((measurePreserving_eval (fun _:Fin (n+1)=>ν) j).comp F).hasLaw.integrable_comp (H.integrable (by norm_num))
  apply compact_remainder_conditional_mean V u _ bp br (cp.trans (le_max_left ..)) J
  intro i hi
  obtain ⟨j,e⟩:=eq i hi
  simp_rw [e]
  exact three_end_point_moments W X raw.measurable ma mb h n cp d0 l r mid j
#print axioms three_end_compact
end KiwiLean.R033
