import KiwiLean.S0003.FiniteChart

/-! Continuity of the no-earlier-hit probability on compact families
of invertible chart differentials. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable (C : Continuous F)
include C

omit [SecondCountableTopology Θ] in
lemma continuous_width (Y : Finset (Coord d)) :
    Continuous (fun A => width ν (chartForms F A) Y) := by
  let f := fun (A : Chart d) θ => breadth Y ((F θ).comp A)
  have K (x : Coord d) :
      Continuous (fun z : Chart d × Θ => ((F z.2).comp z.1) x) :=
    ((C.comp continuous_snd).clm_comp continuous_fst).clm_apply continuous_const
  have H : Continuous f.uncurry := Continuous.sub
    (Continuous.finset_sup'_apply _ (fun x _ => K x))
    (Continuous.finset_inf'_apply _ (fun x _ => K x))
  simpa only [Measure.restrict_univ] using!
    (continuous_parametric_integral_of_continuous (μ := ν) H isCompact_univ)

omit [SecondCountableTopology Θ] in
lemma continuous_chartTest (β : ℝ) (Z : Finset (Coord d)) :
    Continuous (fun A => chartTest ν F β A Z) := by
  unfold chartTest pattern sameProbability
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_const.mul (continuous_width ν F C _)).rexp

variable [Measure.IsOpenPosMeasure ν]
    (b : ∃ t : Fin d → Θ, jac (fun i => F (t i)) ≠ 0)
    {K : Set (Chart d)} (k : IsCompact K) (a : ∀ A ∈ K, 0 < jacobian A)
    {β c : ℝ} (bp : 0 < β) (cp : 0 < c) (dp : 0 < d)

include b k a bp cp dp

theorem chart_continuous : ContinuousOn (chartChance ν F β c) K := by
  intro A h
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε ep
  have p := div_pos ep (show (0:ℝ) < 3 by norm_num)
  obtain ⟨t,n,q⟩ := finite_chart_approx ν F C b k a bp cp dp p
  let g (B : Chart d) := chartTest ν F β B (t.image (site c))
  let f := chartChance ν F β c
  have E (B : Chart d) (hb : B ∈ K) : dist (g B) (f B) ≤ ε/3 := by
    obtain ⟨r,s⟩ := q t (Finset.Subset.refl t) n B hb
    rw [Real.dist_eq,abs_of_nonneg r]
    exact s
  have U : Continuous g := continuous_chartTest ν F C _ _
  have J := Metric.tendsto_nhds.mp (U.continuousWithinAt (x := A) (s := K)) (ε/3) p
  filter_upwards [J,self_mem_nhdsWithin] with B v hb
  have T := dist_triangle (f B) (g B) (f A)
  have W := dist_triangle (g B) (g A) (f A)
  rw [dist_comm (f B) (g B)] at T
  change dist (f B) (f A) < ε
  linarith [E B hb,E A h]

end Arrangement
end KiwiLean.S0003
