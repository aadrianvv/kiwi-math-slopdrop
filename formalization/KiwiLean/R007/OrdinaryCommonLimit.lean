import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Common-limit arguments for the moving endpoint observations. A
sequence-wise limit of the same real-time observable is independent of
the chosen horizons. Uniform approximation then identifies one limit
simultaneously for all the integer side and temperature sequences. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter
open scoped Topology

theorem common_cap_sequence_limit {f : ℝ → ℝ}
    (h : ∀ T : ℕ → ℝ, Tendsto T atTop atTop → ∃ c : ℝ, Tendsto (f ∘ T) atTop (𝓝 c)) :
    ∃ c : ℝ, ∀ T : ℕ → ℝ, Tendsto T atTop atTop → Tendsto (f ∘ T) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := h (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop
  refine ⟨c,?_⟩
  intro T lim
  let U := fun n : ℕ => if n % 2 = 0 then ((n/2 : ℕ) : ℝ) else T (n/2)
  have ul : Tendsto U atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((lim.eventually_ge_atTop x).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop x))
    filter_upwards [eventually_ge_atTop (2*N)] with n en
    obtain ⟨a,b⟩ := hN (n/2) (by omega)
    unfold U
    split <;> assumption
  obtain ⟨d,hd⟩ := h U ul
  have E : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have O : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have eq : d = c := tendsto_nhds_unique_of_eventuallyEq (hd.comp E) hc
    (Eventually.of_forall fun n => by
      simp only [Function.comp_apply,U,show 2*n%2 = 0 by omega,ite_true,show 2*n/2 = n by omega])
  rw [← eq]
  exact (hd.comp O).congr (fun n => by
    simp only [Function.comp_apply,U,show ¬(2*n+1)%2 = 0 by omega,ite_false,show (2*n+1)/2 = n by omega])

theorem common_approximation_limit {I : Type*} (Z : I → ℕ → ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ i, ∀ᶠ n in atTop, |Z i n - d| ≤ ε) :
    ∃ c : ℝ, ∀ i, Tendsto (Z i) atTop (𝓝 c) := by
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨0,fun i => (empty.false i).elim⟩
  | inr non =>
    obtain ⟨i₀⟩ := non
    have H : CauchySeq (Z i₀) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε ep
      obtain ⟨d,hd⟩ := approx (ε/3) (by positivity)
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hd i₀)
      refine ⟨N,?_⟩
      intro m hm n hn
      rw [Real.dist_eq]
      apply lt_of_le_of_lt (abs_sub_le _ d _)
      rw [abs_sub_comm d]
      linarith only [hN m hm,hN n hn,ep]
    obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete H
    refine ⟨c,fun i => Metric.tendsto_nhds.mpr ?_⟩
    intro ε ep
    obtain ⟨d,hd⟩ := approx (ε/3) (by positivity)
    have de : |c-d| ≤ ε/3 := le_of_tendsto ((hc.sub_const d).abs) (hd i₀)
    filter_upwards [hd i] with n hn
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (abs_sub_le _ d _)
    rw [abs_sub_comm d]
    linarith only [hn,de,ep]

#print axioms common_cap_sequence_limit
#print axioms common_approximation_limit
end KiwiLean.R007.Gaussian
