import KiwiLean.R404.QuadJoint
import KiwiLean.R404.QuadAngles

/-! A sufficient condition for the Cardy layout in terms of
scale, accessibility and angular separation. In particular no
conformal limit map or limiting offsets are required. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : ℕ → Set Site} {z : ℕ → Triple} {c : ℝ}

theorem spaced_limit (g : ∀ᶠ n in atTop, Gap (z n) c) (big : 1/2 < c)
    (D : ∀ n, Pointed (V n))
    (base : Stable V (fun n => (D n).edge 0))
    (targets : ∀ i, Stable V (fun n => (D n).edge (z n i))) :
    ∃ a : Triple, Spaced a ∧ Tendsto z atTop (𝓝 a) := by
  have limits (i : Fin 3) : ∃ t, Tendsto (fun n => z n i) atTop (𝓝 t) := by
    obtain ⟨d,t⟩ := angular_limit D base (targets i)
    exact real_limit t (g.mono fun _ h => h.bounds big i)
  choose a lim using limits
  have st : c ≤ a 0 := ge_of_tendsto (lim 0) (g.mono fun _ h => h.start)
  have next : a 0+c ≤ a 1 := le_of_tendsto_of_tendsto ((lim 0).add_const c)
    (lim 1) (g.mono fun _ h => h.next)
  have last : a 1+c ≤ a 2 := le_of_tendsto_of_tendsto ((lim 1).add_const c)
    (lim 2) (g.mono fun _ h => h.last)
  have endpt : a 2+c ≤ 2*π := le_of_tendsto ((lim 2).add_const c) (g.mono fun _ h => h.endpt)
  refine ⟨a,?_,tendsto_pi_nhds.mpr lim⟩
  constructor <;> linarith

structure Placement (s : ℕ → ℕ) (B : ℕ → Set Site) where
  sites : ℕ → Set Site
  dom : ∀ n, Domain (sites n)
  chart : ∀ n, Pointed (sites n)
  marks : ℕ → Triple
  big : Tendsto (fun n => radius (sites n)) atTop atTop
  apart : ∃ c : ℝ, 1/2 < c ∧ ∀ᶠ n in atTop, Gap (marks n) c
  base : Stable sites (fun n => (chart n).edge 0)
  target : ∀ i, Stable sites (fun n => (chart n).edge (marks n i))
  shores : ∀ᶠ n in atTop, ∃ t, Aligned (s n) (B n) t ((chart n).quad (dom n) (marks n))

theorem Placement.layout {s : ℕ → ℕ} {B : ℕ → Set Site} (p : Placement s B) :
    ∃ z, Layout s B z := by
  obtain ⟨c,cp,g⟩ := p.apart
  obtain ⟨a,w,l⟩ := spaced_limit g cp p.chart p.base p.target
  refine ⟨a,w,?_⟩
  intro R δ dp
  filter_upwards [p.big.eventually (eventually_ge_atTop R),
    Metric.tendsto_nhds.mp l δ dp,p.shores] with n big near shores
  obtain ⟨t,align⟩ := shores
  exact ⟨_,p.dom n,p.chart n,_,t,big,near,align⟩

#print axioms Placement.layout

end
end KiwiLean.R404.Triangular.QuadLimit
