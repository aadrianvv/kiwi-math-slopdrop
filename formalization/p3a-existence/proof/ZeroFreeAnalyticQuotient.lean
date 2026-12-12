import NontorsionRemoval
namespace KiwiLean.P3a
open Polynomial Filter

/-- Matching finite local vanishing orders lets us divide by a polynomial
on the entire open disk, including the points removed by cancellation. -/
theorem exists_zero_free_analytic_quotient (F : ℂ → ℂ) (U : ℂ[X]) (hU : U ≠ 0)
    (han : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ F z)
    (hmatch : ∀ z, ‖z‖ < 1 → analyticOrderAt F z = (U.rootMultiplicity z : ℕ∞)) :
    ∃ H : ℂ → ℂ, ∀ z, ‖z‖ < 1 →
      AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ F z = U.eval z * H z := by
  classical
  have hp (x : ℂ) : AnalyticAt ℂ (fun z => U.eval z) x :=
    (AnalyticOnNhd.eval_polynomial U) x (Set.mem_univ _)
  have loc (z : ℂ) (hz : ‖z‖ < 1) : ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G z ∧ G z ≠ 0 ∧ (∀ᶠ x in nhds z, F x = U.eval x * G x) ∧
        ∀ᶠ x in nhds z, x ≠ z → U.eval x ≠ 0 := by
    obtain ⟨g,hg,hg0,hgF⟩ := (han z hz).analyticOrderAt_eq_natCast.mp (hmatch z hz)
    obtain ⟨u,hu,hu0,huU⟩ := (hp z).analyticOrderAt_eq_natCast.mp
      (analyticOrderAt_eq_rootMultiplicity U hU z)
    have hne : ∀ᶠ x in nhds z, u x ≠ 0 := hu.continuousAt.eventually_ne hu0
    refine ⟨fun x => g x / u x, hg.div hu hu0, div_ne_zero hg0 hu0, ?_, ?_⟩
    · filter_upwards [hgF,huU,hne] with x h₁ h₂ h₃
      rw [h₁,h₂,smul_eq_mul,smul_eq_mul, mul_assoc, ← mul_div_assoc, mul_comm (u x) (g x), mul_div_cancel_right₀ _ h₃]
    · filter_upwards [huU,hne] with x hx hne hxz
      rw [hx,smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hxz)) hne
  let G (z : ℂ) (hz : ‖z‖ < 1) := Classical.choose (loc z hz)
  let H (z : ℂ) : ℂ := if h : ‖z‖ < 1 then G z h z else 1
  have hH (z : ℂ) (hz : ‖z‖ < 1) : H z = G z hz z := by simp only [H,dite_eq_left hz]
  have hprod (z : ℂ) (hz : ‖z‖ < 1) : F z = U.eval z * H z := by
    rw [hH z hz]
    exact (Classical.choose_spec (loc z hz)).2.2.1.self_of_nhds
  refine ⟨H, fun z hz => ⟨?_, ?_, hprod z hz⟩⟩
  · have hs := Classical.choose_spec (loc z hz)
    have hball : ∀ᶠ x in nhds z, ‖x‖ < 1 := by
      have hball' : Metric.ball (0 : ℂ) 1 ∈ nhds z :=
        Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
      filter_upwards [hball'] with x hx
      simpa only [Metric.mem_ball,dist_zero_right] using hx
    have heq : H =ᶠ[nhds z] G z hz := by
      filter_upwards [hball,hs.2.2.1,hs.2.2.2] with x hxh hprod' hu
      by_cases hx : x = z
      · subst x
        exact hH z hz
      have hh := (hprod x hxh).symm.trans hprod'
      exact mul_left_cancel₀ (hu hx) hh
    exact hs.1.congr heq.symm
  · rw [hH z hz]
    exact (Classical.choose_spec (loc z hz)).2.1

#print axioms exists_zero_free_analytic_quotient
end KiwiLean.P3a
