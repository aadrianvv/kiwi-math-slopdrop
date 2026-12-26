import KiwiLean.R404.DriveArcTogether
import KiwiLean.R404.DriveUniversal

/-! Uniformity over simultaneously painted domains, angular widths
near their targets, and all sufficiently late variable tests. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {ι : Type} [Nonempty ι]

private structure Trial (w : ι → ℝ) where
  sites : Set Site
  dom : Domain sites
  chart : Pointed sites
  marks : ι → Mark chart
  index : ℕ
  scale : ℝ
  positive : 0 < scale
  big : scale ≤ radius sites
  late : scale ≤ index
  close : ∀ i, dist (marks i).width (w i) ≤ scale⁻¹

theorem uniform_joint (s : Finset ι) (w : ι → ℝ)
    {G : ι → Set ℂ → ℝ} {H : ℕ → ι → Set ℂ → ℝ}
    (g : ∀ i, VariableTest (fun n => H n i) (G i)) :
    ∃ L : ℝ, ∀ e : ℝ, 0 < e → ∃ A : ℝ, 0 < A ∧ ∀ U : Set Site, Domain U →
      A ≤ radius U → ∀ D : Pointed U, ∀ M : ι → Mark D,
      (∀ i, dist (M i).width (w i) ≤ A⁻¹) →
      ∀ n : ℕ, A ≤ n → dist (jointMean s M (H n)) L < e := by
  let value := fun x : Trial w => jointMean s x.marks (H x.index)
  have limit (x : ℕ → Trial w) (_ : ∀ n, 0 ≤ (x n).scale)
      (large : Tendsto (fun n => (x n).scale) atTop atTop) :
      ∃ L, Tendsto (fun n => value (x n)) atTop (𝓝 L) := by
    have late : Tendsto (fun n => (x n).index) atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro N
      filter_upwards [large.eventually (eventually_ge_atTop (N:ℝ))] with n hn
      exact_mod_cast hn.trans (x n).late
    have width (i) : Tendsto (fun n => ((x n).marks i).width) atTop (𝓝 (w i)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (x n).close i) large.inv_tendsto_atTop
    exact joint (U:=fun n => (x n).sites) (D:=fun n => (x n).chart)
      (fun n => (x n).dom) (tendsto_atTop_mono (fun n => (x n).big) large) (fun n => (x n).marks)
      width s (G:=G) (H:=fun n => H (x n).index)
      (fun i => ⟨fun _ => (g i).unit _,fun _ hi => (g i).kernel _ (late.comp hi)⟩)
  obtain ⟨L,hL⟩ := radius_uniform Trial.scale value 0 limit
  refine ⟨L,?_⟩
  intro e ep
  obtain ⟨R,hR⟩ := hL e ep
  have p : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max R 1,p,?_⟩
  intro U dom big D M close n late
  exact hR ⟨U,dom,D,M,n,_,p,big,late,close⟩ (le_max_left _ _)

#print axioms uniform_joint

end Shadow

end
end KiwiLean.R404.Triangular.Drive
