import KiwiLean.R404.RingRoughCompactSwitch
import KiwiLean.R404.RingEndpointCharge

/-! # The unconditioned and joint marked switch prices from compact interior observations

All three ordinary connectivity tests use the same original exterior colours.
An arbitrary extra observation is allowed. No regularity of the outer
boundary, lower bound on the central scale, or independence is needed. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead KiwiLean.R404.Triangular.PivotalAngle
open scoped Topology

theorem critical_compact_switch {g ε δ : ℝ} (gp : 0 < g) (ep : 0 < ε) (dp : 0 < δ) :
    ∃ d w M : ℝ, 0 < d ∧ 8*d ≤ w ∧ w ≤ δ ∧
      ∀ {V : Set Site} (dom : Domain V), M ≤ radius V → ∀ (D : Pointed V) (z : Triple),
        g ≤ z 0 → g ≤ z 1-z 0 → g ≤ z 2-z 1 → g ≤ 2*π-z 2 →
        ∀ {s : ℝ}, 10*s ≤ 1/4 → ∀ C ⊆ roundTiles D.toDiskMap s,
        (∀ x ∈ C, ∀ y ∈ C, Walk C x y) →
        ∀ p ∈ Icc (d/2) d, ∀ q ∈ Icc w (2*w), ∀ G : Set Config,
          |(siteLaw critical).real (G ∩ switchEvent (D.quad dom z) C) -
            (siteLaw critical).real (G ∩ compactTriple V
              {x | ‖D.relative (center x)‖ < 1-p}
              (D.arcTube 0 (z 0) q) (D.arcTube (z 1) (z 2) q) C)| < ε := by
  obtain ⟨d,w,M,ds,dw,small,price⟩ :=
    critical_interior_read gp ep (lt_min dp (show (0:ℝ) < 1/16 by norm_num))
  have vanish : Tendsto (fun r : ℝ => tileConstant*r^(-holder)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  obtain ⟨L,mesh⟩ := eventually_atTop.mp (vanish.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num))
  refine ⟨d,w,max M L,ds,dw,small.trans (min_le_left ..),?_⟩
  intro V dom vm D z f m t l s thin C sub conn p hp q hq G
  let S := {x | ‖D.relative (center x)‖ < 1-p}
  have fit := sub.trans (D.round_deep_sites thin (mesh _ (max_le_iff.mp vm).2).le)
  have core : D.deepSites d ⊆ S ∪ Vᶜ := by
    intro x hx
    by_cases vx : x ∈ V
    · exact Or.inl (((D.deepSites_iff vx d).mp hx).trans_le (sub_le_sub_left hp.2 1))
    exact Or.inr vx
  have monotone (a b : ℝ) : Monotone (D.arcTube a b) := by
    rintro u v uv x ⟨r,hr,near⟩
    exact ⟨r,hr,near.trans uv⟩
  apply (conditioned_panel_error (siteLaw critical) (B:={ω | ¬ D.interiorRead z d w ω}) ?_).trans_lt
    (price dom (max_le_iff.mp vm).1 D z f m t l)
  intro ω safe
  have read : D.interiorRead z d w ω := of_not_not safe
  have eq := D.compact_switch_on_good dom read dw (small.trans (min_le_right ..)) core
    (monotone _ _ hq.1) (monotone _ _ hq.2) (monotone _ _ hq.1) (monotone _ _ hq.2) fit conn
  have same : (openSites ω ∩ V) ∩ (S ∪ Vᶜ) = (openSites ω ∩ V) ∩ S := by
    ext x
    by_cases vx : x ∈ V <;> simp [vx]
  unfold compactTriple at eq
  simp only [mem_ofPred_eq,same] at eq
  exact eq

#print axioms critical_compact_switch
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
