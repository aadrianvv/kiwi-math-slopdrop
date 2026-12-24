module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.P1a
open Filter Set Metric
open scoped Topology RealInnerProductSpace

/-- Approximate weak separation of two nonempty supports by unit normals
passes to a genuine weak separating hyperplane. The supporting sets
need not be closed, since each tested point is treated individually
after choosing a single subsequence of normals and offsets. -/
theorem limit_support_separation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A B : Set V) (hA : A.Nonempty) (hB : B.Nonempty)
    (u : ℕ → V) (c ε : ℕ → ℝ) (hu : ∀ n, ‖u n‖=1)
    (hε : Tendsto ε atTop (𝓝 0))
    (hl : ∀ x∈A, ∀ᶠ n in atTop, c n≤⟪u n,x⟫+ε n)
    (hr : ∀ x∈B, ∀ᶠ n in atTop, ⟪u n,x⟫≤c n+ε n) :
    ∃ (φ : V →ₗ[ℝ] ℝ) (b : ℝ), φ≠0 ∧
      (∀ x∈A,b≤φ x) ∧ (∀ x∈B,φ x≤b) := by
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  let K := sphere (0:V) 1 ×ˢ Icc (-‖y‖-1) (‖x‖+1)
  have hc : ∀ᶠ n in atTop, (u n,c n)∈K := by
    have Hε : ∀ᶠ n in atTop, ε n<1 := hε.eventually_lt_const (by norm_num)
    filter_upwards [Hε,hl x hx,hr y hy] with n he hcx hcy
    have hx' : |⟪u n,x⟫|≤‖x‖ := by simpa [Real.norm_eq_abs,hu] using norm_inner_le_norm (𝕜 := ℝ) (u n) x
    have hy' : |⟪u n,y⟫|≤‖y‖ := by simpa [Real.norm_eq_abs,hu] using norm_inner_le_norm (𝕜 := ℝ) (u n) y
    refine ⟨by simpa [K,dist_zero_right] using hu n,?_,?_⟩
    · have h := (abs_le.mp hy').1; linarith
    · have h := (abs_le.mp hx').2; linarith
  obtain ⟨⟨v,b⟩,hv,s,hs,hlim⟩ :=
    ((isCompact_sphere (0:V) 1).prod isCompact_Icc).tendsto_subseq' hc.frequently
  have hn : ‖v‖=1 := by simpa [dist_zero_right] using hv.1
  let φ : V →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hφ : φ≠0 := by
    intro h
    have H := congrArg (fun f : V →ₗ[ℝ] ℝ => f v) h
    change ⟪v,v⟫=0 at H
    rw [real_inner_self_eq_norm_sq,hn] at H
    norm_num at H
  have hU : Tendsto (u ∘ s) atTop (𝓝 v) := by exact (continuous_fst.tendsto (v,b)).comp hlim
  have hC : Tendsto (c ∘ s) atTop (𝓝 b) := by exact (continuous_snd.tendsto (v,b)).comp hlim
  have hE : Tendsto (ε ∘ s) atTop (𝓝 0) := hε.comp hs.tendsto_atTop
  refine ⟨φ,b,hφ,?_,?_⟩
  · intro z hz
    have huZ : Tendsto (fun n => ⟪u (s n),z⟫) atTop (𝓝 ⟪v,z⟫) :=
      hU.inner tendsto_const_nhds
    have H := (hs.tendsto_atTop.eventually (hl z hz))
    change b≤⟪v,z⟫
    simpa only [add_zero] using
      le_of_tendsto_of_tendsto hC (huZ.add hE) H
  · intro z hz
    have huZ : Tendsto (fun n => ⟪u (s n),z⟫) atTop (𝓝 ⟪v,z⟫) :=
      hU.inner tendsto_const_nhds
    have H := hs.tendsto_atTop.eventually (hr z hz)
    change ⟪v,z⟫≤b
    simpa only [add_zero] using
      le_of_tendsto_of_tendsto huZ (hC.add hE) H

#print axioms limit_support_separation
end KiwiLean.P1a
