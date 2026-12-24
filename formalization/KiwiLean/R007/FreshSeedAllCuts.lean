import KiwiLean.R007.FreshSeedRelative
/-! The free first wing controls the *entire countable* system, not just
a fixed collection of early cuts. No bound on the random thresholds and no
independence within the rest of the environment are required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.FreshSeed
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

theorem all_cuts_seed_relative {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (Y Z:ℕ→Ω→ℝ) (my:∀i,Measurable (Y i)) (mz:∀i,Measurable (Z i))
    {e:ℝ} (he:0≤e) (dom:∀i w,Z i w≤Y i w+e) :
    ENNReal.ofReal (exp (-e))*(μ.prod (expMeasure 1)) {z|∀i,Y i z.1≤z.2} ≤
       (μ.prod (expMeasure 1)) {z|∀i,Z i z.1≤z.2} := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let ν:=μ.prod (expMeasure 1)
  let A (W:ℕ→Ω→ℝ) (n:ℕ):Set (Ω×ℝ) := {z|∀i∈Finset.range (n+1),W i z.1≤z.2}
  have conv (W:ℕ→Ω→ℝ) (m:∀i,Measurable (W i)) :
      Tendsto (fun n=>ν (A W n)) atTop (𝓝 (ν {z|∀i,W i z.1≤z.2})) := by
    have me (n:ℕ):MeasurableSet (A W n) := by
      change MeasurableSet {z:Ω×ℝ|∀i∈Finset.range (n+1),W i z.1≤z.2}
      simp only [Set.ofPred_forall];exact (Finset.range (n+1)).measurableSet_biInter
        (fun i _=>measurableSet_le ((m i).comp measurable_fst) measurable_snd)
    have down:Antitone (A W):=by intro n m h z hz i hi;exact hz i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ h)))
    have all:(⋂n,A W n)={z|∀i,W i z.1≤z.2}:=by ext z;simp only [Set.mem_iInter,Set.mem_ofPred_eq,A];exact ⟨fun h i=>h i i (Finset.mem_range.mpr (Nat.lt_succ_self _)),fun h _ i _=>h i⟩
    rw [←all];exact tendsto_measure_iInter_atTop (fun i=>(me i).nullMeasurableSet) down ⟨0,measure_ne_top ν _⟩
  apply le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul (conv Y my) (Or.inr ENNReal.ofReal_ne_top)) (conv Z mz)
  exact Eventually.of_forall fun n=>finite_seed_relative μ (Finset.range (n+1)) ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    Y Z (fun i _=>my i) (fun i _=>mz i) he (fun i _=>dom i)
#print axioms all_cuts_seed_relative
end KiwiLean.R007.FreshSeed
