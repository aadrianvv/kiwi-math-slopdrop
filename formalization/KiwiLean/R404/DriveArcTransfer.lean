import KiwiLean.R404.DriveArcApprox

/-! An observable which agrees with a readable test outside an arbitrarily
small exceptional event can itself be read on common fine grids. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric BoundedContinuousFunction
namespace Shadow
open Polygon
local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {K A M b q : ℝ}
    {P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b}
    {X Y : ℕ → Config → ℝ}

namespace Readable

theorem transfer (mx : ∀ n, Measurable (X n)) (ux : ∀ n ω, X n ω ∈ Icc (0:ℝ) 1)
    (close : ∀ h : ℝ, 0 < h → ∃ Y, Readable P Y ∧
      ∀ᶠ n in atTop, ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ h ∧
        ∀ ω ∉ E, Y n ω = X n ω) : Readable P X := by
  refine ⟨mx,ux,?_⟩
  intro h hp
  obtain ⟨Y,ry,good⟩ := close _ (half_pos hp)
  filter_upwards [ry.approx _ (half_pos hp)] with δ ok
  filter_upwards [ok] with m grid
  obtain ⟨g,u,lim⟩ := grid
  refine ⟨g,u,?_⟩
  filter_upwards [lim,good] with n i j
  obtain ⟨B,mb,cb,sb⟩ := i
  obtain ⟨D,md,cd,sd⟩ := j
  refine ⟨B ∪ D,mb.union md,(measureReal_union_le ..).trans ?_,?_⟩
  · exact (add_le_add cb cd).trans_eq (add_halves _)
  intro ω clear z
  rw [← sd ω (fun m => clear (Or.inr m))]
  exact (sb ω (fun m => clear (Or.inl m)) z).trans (half_le_self hp.le)

theorem masses {ι : Type} [Fintype ι] {E : ℕ → ι → Set Config}
    (dom : ∀ n, Domain (U n)) (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (ap : 0 ≤ A) (me : ∀ n i, MeasurableSet (E n i))
    (good : ∀ i, Readable P (fun n => (E n i).indicator (fun _ => (1:ℝ)))) :
    ∃ L, Tendsto (fun n => (crit).real (⋂ i, E n i)) atTop (𝓝 L) := by
  obtain ⟨L,lim⟩ := (product Finset.univ good).limit (fun n => (dom n).1) large qp ap
  refine ⟨L,lim.congr ?_⟩
  intro n
  have eq (ω : Config) : ∏ i, (E n i).indicator (fun _ => (1:ℝ)) ω =
      (⋂ i, E n i).indicator (fun _ => (1:ℝ)) ω := by
    by_cases h : ω ∈ ⋂ i, E n i
    · rw [indicator_of_mem h]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (mem_iInter.mp h i) _
    rw [indicator_of_notMem h]
    simp only [mem_iInter,not_forall] at h
    obtain ⟨i,no⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem no _)
  simp_rw [eq]
  rw [integral_indicator (MeasurableSet.iInter (me n)),setIntegral_const,smul_eq_mul,mul_one]

#print axioms transfer
#print axioms masses
end Readable

end Shadow

end
end KiwiLean.R404.Triangular.Drive
