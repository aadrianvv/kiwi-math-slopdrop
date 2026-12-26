import KiwiLean.R404.DriveCoreLaw
import KiwiLean.R404.DriveUniversal

/-! A universal weak law for the component of zero.
The limiting value depends only on the kernel-continuous test.
The domain, its shape, the chosen Riemann chart and its rotation
may vary freely as the conformal radius tends to infinity. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem DomainTest.constant {G : Set ℂ → ℝ} (g : DomainTest G) :
    VariableTest (fun _ => G) G :=
  ⟨fun _ => g.unit,fun _ _ => g.kernel⟩

private structure MarkedDomain where
  sites : Set Site
  dom : Domain sites
  chart : Pointed sites

theorem uniform_core {G : Set ℂ → ℝ} (g : DomainTest G) :
    ∃ L : ℝ, ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ U : Set Site, Domain U →
      B ≤ radius U → ∀ D : Pointed U, dist (coreMean D G) L < e := by
  obtain ⟨R,law⟩ := core_law
  let r := fun X : MarkedDomain => radius X.sites
  let v := fun X : MarkedDomain => coreMean X.chart G
  have limit (x : ℕ → MarkedDomain) (size : ∀ n, R ≤ r (x n))
      (large : Tendsto (fun n => r (x n)) atTop atTop) :
      ∃ L, Tendsto (fun n => v (x n)) atTop (𝓝 L) := by
    obtain ⟨L,hL⟩ := law (fun n => (x n).sites) (fun n => (x n).dom)
      size large (fun n => (x n).chart) G g
    exact ⟨L,hL _ g.constant⟩
  obtain ⟨L,hL⟩ := radius_uniform r v R limit
  refine ⟨L,?_⟩
  intro e ep
  obtain ⟨B,hB⟩ := hL e ep
  exact ⟨B,fun U dom big D => hB ⟨U,dom,D⟩ big⟩

theorem universal_core {G : Set ℂ → ℝ} (g : DomainTest G) :
    ∃ L : ℝ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) →
      Tendsto (fun n => radius (U n)) atTop atTop → ∀ D : ∀ n, Pointed (U n),
      ∀ F, VariableTest F G → Tendsto (fun n => coreMean (D n) (F n)) atTop (𝓝 L) := by
  obtain ⟨L,unif⟩ := uniform_core g
  obtain ⟨R,law⟩ := core_law
  refine ⟨L,?_⟩
  intro U dom large D F f
  obtain ⟨k,hk⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop R))
  have later : Tendsto (fun n : ℕ => n+k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  obtain ⟨A,hA⟩ := law (fun n => U (n+k)) (fun _ => dom _) (fun n => hk _ (Nat.le_add_left k n))
    (large.comp later) (fun n => D (n+k)) G g
  have same : Tendsto (fun n => coreMean (D (n+k)) G) atTop (𝓝 L) := by
    apply Metric.tendsto_nhds.mpr
    intro e ep
    obtain ⟨B,hB⟩ := unif e ep
    filter_upwards [(large.comp later).eventually (eventually_ge_atTop B)] with n hn
    exact hB _ (dom _) hn _
  rw [← tendsto_nhds_unique (hA _ g.constant) same]
  apply (tendsto_add_atTop_iff_nat k).mp
  exact hA (fun n => F (n+k)) ⟨fun _ => f.unit _,fun _ hi => f.kernel _ (later.comp hi)⟩

#print axioms uniform_core
#print axioms universal_core

end
end KiwiLean.R404.Triangular.Drive
