import KiwiLean.R412.ProfileWindowBound
import KiwiLean.R412.ChartProfiles

/-!
# R412: the profile part of the density bound on the actual quotient

One common minimizing chart works simultaneously for the profile
density estimates of all its carried nets. No estimate against the
quotient or choice of an unwrapping is part of the input. The center
of the ball need not be in the given support.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412
open Threshold

variable {X B L I : Type*} {G : Atlas X B L}

theorem chart_profile_density [Fintype L] [DecidableEq L] [Fintype I] [Nonempty I]
    (charts : I → StarData G) (hc : ∀ x y, ∃ p, G.path x y p) :
    ∃ (π : PseudoMetricSpace X) (best : X → X → Route L),
      (∀ x y, best x y ∈ Route.candidates L ∧ G.path x y (best x y) ∧
        pdist π x y = commonMax (fun i => (charts i).localMetric.chart) x y (best x y) ∧
        ∀ i, (charts i).localMetric.chart.cost x y (best x y) ≤ pdist π x y) ∧
      (∀ x y p, G.path x y p →
        pdist π x y ≤ commonMax (fun i => (charts i).localMetric.chart) x y p) ∧
      ∀ (i : I) (J A : Type*) [Fintype J] (W : RawNet X J) (F : Family A X)
        (D ε b K t R s Δ : ℝ) (H : AnchorOrder W D ε)
        (hs : 0 < s) (_ : 0 < K) (_ : 1 ≤ b) (_ : 0 < R) (_ : R ≤ t)
        (_ : 1 ≤ Δ) (_ : 1000000 * Δ ≤ W.norm)
        (S : Finset X) (U : Finset A) (z : X),
        let N := F.net W hs.le H.scale_pos K
        N.Carried (charts i) b S →
        (∀ j, ∑ a ∈ F.labels, F.mass a * oscillation (F.points a) (W.value j) ≤ 2*K) →
        (∀ a ∈ U, ∀ x ∈ F.points a, ∀ y ∈ F.points a, H.ρ y - H.ρ x ≤ 200*Δ*D) →
        (∀ x ∈ S, pdist π z x ≤ 3*t) →
        U ⊆ F.labels → (∀ a ∈ U, F.points a ⊆ S) →
        (∀ a ∈ U, (∃ j, R ≤ oscillation (F.points a) (N.beta j)) ∨
          R ≤ oscillation (F.points a) N.gamma) →
        ∑ a ∈ U, F.mass a ≤ 18000000 * W.norm * b * K * t / (ε * R) := by
  obtain ⟨π,best,h,hm⟩ := star_quotient charts hc
  refine ⟨π,best,h,hm,?_⟩
  intro i J A _ W F D ε b K t R s Δ H hs hk hb hr ht hd hnorm S U z N
    hnet hbudget hspan hball hu hh hcharge
  have he := H.scale_pos
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have ht' := hr.trans_le ht
  have hw : 0 < W.norm := zero_lt_one.trans_le W.norm_ge
  rcases U.eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty]
    positivity
  have hn' : S.Nonempty := by
    obtain ⟨a,ha⟩ := hn
    rcases hcharge a ha with ⟨j,hj⟩|hj
    · exact (osc_pos_nonempty (hr.trans_le hj)).mono (hh a ha)
    · exact (osc_pos_nonempty (hr.trans_le hj)).mono (hh a ha)
  have ht'' : R ≤ b*(6*t) := by nlinarith
  have hp (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) : N.comparison x y (b*(6*t)) := by
    have hu' := pdist_tri π x z y
    rw [pdist_sym π x z] at hu'
    have hxy : pdist π x y ≤ 6*t := by linarith [hball x hx,hball y hy]
    exact N.comparison_on_chart hb'.le hnet hx hy (h x y).2.1 (((h x y).2.2.2 i).trans hxy)
  apply (H.profile_density hs hk hr ht'' hbudget hd hnorm hspan hn' hp hu hh hcharge).trans
  exact le_of_eq (by ring)

end KiwiLean.R412
