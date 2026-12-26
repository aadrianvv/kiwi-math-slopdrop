import KiwiLean.R033.SublinearDoubling

/-! A limit along every sequence escaping to infinity gives one common limit by interleaving. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem limit_of_all_escapes (p : ℝ → ℝ)
    (seq : ∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∃ b : ℝ, Tendsto (p ∘ u) atTop (𝓝 b)) :
    ∃ b : ℝ, Tendsto p atTop (𝓝 b) := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := seq _ nat
  refine ⟨b,Filter.tendsto_iff_seq_tendsto.mpr ?_⟩
  intro u hu
  let v : ℕ → ℝ := fun n => if n % 2 = 0 then ((n/2 : ℕ) : ℝ) else u (n/2)
  have esc : Tendsto v atTop atTop := by
    have d : Tendsto (fun n : ℕ => n/2) atTop atTop :=
      tendsto_atTop.mpr fun k => eventually_atTop.2 ⟨2*k,fun n hn => by omega⟩
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [(nat.comp d).eventually_ge_atTop x,(hu.comp d).eventually_ge_atTop x]
      with n a b
    unfold v
    split
    · exact a
    · exact b
  obtain ⟨c,hc⟩ := seq v esc
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.mpr fun k => eventually_atTop.2 ⟨k,fun n hn => by omega⟩
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop.mpr fun k => eventually_atTop.2 ⟨k,fun n hn => by omega⟩
  have same : c = b := by
    refine tendsto_nhds_unique ((hc.comp even).congr ?_) hb
    intro n
    simp [v]
  rw [← same]
  refine (hc.comp odd).congr ?_
  intro n
  simp only [Function.comp_apply,v,show (2*n+1)%2 ≠ 0 by omega,ite_false,
    show (2*n+1)/2=n by omega]

#print axioms limit_of_all_escapes
end KiwiLean.R033
