import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # The moving-parameter sequential criterion for joint local limits

This isolates both continuity of the limiting profile and uniformity on
compact parameter-volume ranges. It applies to a product of the parameter
and volume spaces, not only to a one-dimensional parameter.
-/

set_option autoImplicit false
open Set Filter Function
open scoped Topology

namespace KiwiLean.R404

theorem continuous_of_moving_parameter {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ℕ → X → Y) (g : X → Y)
    (hseq : ∀ (k : ℕ → ℕ) (u : ℕ → X) (x : X), Tendsto k atTop atTop →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => F (k n) (u n)) atTop (𝓝 (g x))) :
    Continuous g := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hex (n : ℕ) : ∃ k ≥ n, dist (F k (u n)) (g (u n)) < ε/2 := by
    have H := hseq id (fun _ => u n) (u n) tendsto_id tendsto_const_nhds
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp H (ε/2) (half_pos hε)
    exact ⟨max n N,le_max_left _ _,hN _ (le_max_right _ _)⟩
  choose k hk hclose using hex
  have hK : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hseq k u x hK hu) (ε/2) (half_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  have H := dist_triangle (g (u n)) (F (k n) (u n)) (g x)
  have H₁ : dist (g (u n)) (F (k n) (u n)) < ε/2 := by rw [dist_comm]; exact hclose n
  exact H.trans_lt (by linarith only [H₁,hN n hn])

theorem uniformOn_compact_of_moving_parameter {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ℕ → X → Y) (g : X → Y)
    (hseq : ∀ (k : ℕ → ℕ) (u : ℕ → X) (x : X), Tendsto k atTop atTop →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => F (k n) (u n)) atTop (𝓝 (g x)))
    {K : Set X} (hK : IsCompact K) : TendstoUniformlyOn F g atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hb
  have hbad (N : ℕ) : ∃ k ≥ N, ∃ x ∈ K, ε ≤ dist (g x) (F k x) := by
    by_contra h
    apply hb
    refine eventually_atTop.mpr ⟨N,fun k hk x hx => ?_⟩
    exact lt_of_not_ge (fun he => h ⟨k,hk,x,hx,he⟩)
  choose k hk u hmem hfar using hbad
  obtain ⟨x,_,s,hs,hu⟩ := hK.tendsto_subseq hmem
  have hidx : Tendsto (k ∘ s) atTop atTop := (tendsto_atTop_mono hk tendsto_id).comp hs.tendsto_atTop
  have hf := hseq (k∘s) (u∘s) x hidx hu
  have hg := (continuous_of_moving_parameter F g hseq).continuousAt.tendsto.comp hu
  obtain ⟨N₁,h₁⟩ := Metric.tendsto_atTop.mp hf (ε/2) (half_pos hε)
  obtain ⟨N₂,h₂⟩ := Metric.tendsto_atTop.mp hg (ε/2) (half_pos hε)
  let n := max N₁ N₂
  have H := dist_triangle (g (u (s n))) (g x) (F (k (s n)) (u (s n)))
  rw [dist_comm (g x) (F _ _)] at H
  have t₁ : dist (F (k (s n)) (u (s n))) (g x) < ε/2 := h₁ n (le_max_left _ _)
  have t₂ : dist (g (u (s n))) (g x) < ε/2 := h₂ n (le_max_right _ _)
  exact (not_lt_of_ge (hfar (s n))) (H.trans_lt (by linarith only [t₁,t₂]))

#print axioms continuous_of_moving_parameter
#print axioms uniformOn_compact_of_moving_parameter

end KiwiLean.R404
