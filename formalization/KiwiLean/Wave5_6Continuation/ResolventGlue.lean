import KiwiLean.Wave5_6Continuation.ResolventMeromorphic

namespace KiwiLean.Wave5_6.Continuation
open Filter
open scoped Topology

theorem meromorphic_normal_identity_ball {r : ℝ} (hr : 0 < r)
    {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f (Metric.ball 0 r)) (hg : MeromorphicNFOn g (Metric.ball 0 r))
    (hfg : f =ᶠ[𝓝 0] g) : Set.EqOn f g (Metric.ball 0 r) := by
  let B := Metric.ball (0:ℂ) r
  let h := f-g
  have H : MeromorphicOn h B := fun z hz => (hf hz).meromorphicAt.sub (hg hz).meromorphicAt
  have h0 : (0 : ℂ) ∈ B := Metric.mem_ball_self hr
  have hO : meromorphicOrderAt h 0 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr hz
  intro z hz
  have ho := H.meromorphicOrderAt_eq_top_of_isPreconnected (convex_ball _ _).isPreconnected h0 hz hO
  have he : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp ho] with w hw
    exact sub_eq_zero.mp hw
  exact ((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz)).mp he |>.eq_of_nhds

theorem meromorphic_normal_glue {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (h : ∀ r : ℝ, 0 < r → ∃ f : ℂ → ℂ, MeromorphicOn f (Metric.ball 0 r) ∧ f =ᶠ[𝓝 0] g) :
    ∃ F : ℂ → ℂ, (∀ z, MeromorphicNFAt F z) ∧ F =ᶠ[𝓝 0] g := by
  classical
  let U (n : ℕ) := Metric.ball (0:ℂ) ((n:ℝ)+1)
  have h0 (n : ℕ) : (0 : ℂ) ∈ U n := Metric.mem_ball_self (by positivity)
  have hex (n : ℕ) : ∃ f : ℂ → ℂ, MeromorphicOn f (U n) ∧ f =ᶠ[𝓝 0] g :=
    h _ (by positivity)
  choose f hf hgerm using hex
  let G n := toMeromorphicNFOn (f n) (U n)
  have hG (n : ℕ) : MeromorphicNFOn (G n) (U n) := meromorphicNFOn_toMeromorphicNFOn _ _
  have gG (n : ℕ) : G n =ᶠ[𝓝 0] g := by
    have H := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (hf n) (h0 n)
    have hF : AnalyticAt ℂ (f n) 0 := hg.congr (hgerm n).symm
    rw [toMeromorphicNFAt_eq_self.mpr hF.meromorphicNFAt] at H
    exact H.trans (hgerm n)
  have hmono {n m : ℕ} (h : n ≤ m) : U n ⊆ U m := Metric.ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ h))
  have agree (n m : ℕ) (z : ℂ) (hn : z ∈ U n) (hm : z ∈ U m) : G n z = G m z := by
    have H (a b : ℕ) (h : a ≤ b) (ha : z ∈ U a) : G a z = G b z :=
      meromorphic_normal_identity_ball (r:=(a:ℝ)+1) (by positivity)
        (hG a) (fun w hw => hG b (hmono h hw)) ((gG a).trans (gG b).symm) ha
    rcases le_total n m with h | h
    · exact H n m h hn
    · exact (H m n h hm).symm
  have cover (z : ℂ) : ∃ n, z ∈ U n := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    refine ⟨n,?_⟩
    change z ∈ Metric.ball 0 ((n:ℝ)+1)
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  let F z := G (Classical.choose (cover z)) z
  have he (n : ℕ) (z : ℂ) (hz : z ∈ U n) : F =ᶠ[𝓝 z] G n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact agree _ _ w (Classical.choose_spec (cover w)) hw
  exact ⟨F,fun z => by
    obtain ⟨n,hn⟩ := cover z
    exact meromorphicNFAt_congr (he n z hn).symm |>.mp (hG n hn),
    (he 0 0 (h0 0)).trans (gG 0)⟩

/-- Scalar meromorphic continuation of a power-approximable resolvent. -/
theorem meromorphic_scalar_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (T : End E) {m : ℕ} (hm : 0 < m)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : (Fin n → ℂ) →L[ℂ] E)
      (P : E →L[ℂ] (Fin n → ℂ)), ‖rankResidual T m U P‖ < ε)
    (x : E) (L : E →L[ℂ] ℂ) :
    ∃ F : ℂ → ℂ, (∀ z, MeromorphicNFAt F z) ∧ F =ᶠ[𝓝 0] fun z => L (zResolvent T z x) := by
  have hZ : ‖(0:ℂ) • T‖ < 1 := by simp
  have hZ' := ((ContinuousLinearMap.apply ℂ E x).analyticAt _).fun_comp (zResolvent_analytic hZ)
  exact meromorphic_normal_glue ((L.analyticAt _).fun_comp hZ')
    (fun _ hr => meromorphic_chart_on_ball T hm hApprox x L hr)

#print axioms meromorphic_scalar_resolvent
end KiwiLean.Wave5_6.Continuation
