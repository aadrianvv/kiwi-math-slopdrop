import KiwiLean.R404.DriveOscLimit

/-! Extract an ordinary uniformly convergent subsequence and
extend its limit by constants past the ends of the interval. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Calm
variable {T : ℝ} {a : ℕ → ℝ → ℝ} (h : Calm T a)
include h

theorem extract (tp : 0 ≤ T) :
    ∃ (l : ℕ → ℕ) (f : ℝ → ℝ), Tendsto l atTop atTop ∧ Continuous f ∧
      TendstoUniformlyOn (a ∘ l) f atTop (Icc 0 T) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tail : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g,cont,lim⟩ := h.uniform tail
  let f := fun t => g (max (min t T) 0)
  have cf : Continuous f := cont.comp_continuous (by fun_prop)
    (fun t => ⟨le_max_right _ _,max_le (min_le_right _ _) tp⟩)
  have pick (k : ℕ) : ∃ n ≥ k, ∀ t ∈ Icc 0 T, dist (g t) (a n t) < 1/((k:ℝ)+1) :=
    (((eventually_ge_atTop k).filter_mono tail).and
      (Metric.tendstoUniformlyOn_iff.mp lim _ (by positivity : 0 < 1/((k:ℝ)+1)))).exists
  choose l high bound using pick
  refine ⟨l,f,tendsto_atTop_mono high tendsto_id,cf,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε ep
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop k] with n hn t ht
  have large : 1/ε < n+1 := by
    have le : (k:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have sm : 1/((n:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ ep).mp large]
  rw [show f t = g t by unfold f;rw [min_eq_left ht.2,max_eq_left ht.1]]
  exact (bound n t ht).trans sm

end Calm
#print axioms Calm.extract

end
end KiwiLean.R404.Triangular.Drive
