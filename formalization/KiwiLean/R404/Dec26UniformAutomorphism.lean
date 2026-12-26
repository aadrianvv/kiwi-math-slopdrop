import KiwiLean.R404.Dec26MobiusDisk
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact convergence of a relative chart at a changing interior
observer. Neither the bare rotation nor its limit need be known.
The probe itself may meet the unit circle. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

open Set Metric Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem M_uniform {α ι : Type*} {l : Filter ι} [NeBot l] {K : Set α}
    {A : ι → ℂ} {a : ℂ} (ha : ‖a‖<1) (pa : Tendsto A l (𝓝 a))
    {F : ι → α → ℂ} {f : α → ℂ} (pf : TendstoUniformlyOn F f l K)
    (bound : ∀ᶠ i in l, ∀ x∈K, ‖F i x‖≤1) :
    TendstoUniformlyOn (fun i x => M (A i) (F i x)) (fun x => M a (f x)) l K := by
  obtain ⟨r,ar,ro⟩ := exists_between ha
  let B := closedBall (0:ℂ) r ×ˢ closedBall (0:ℂ) 1
  let g := fun x : ℂ × ℂ => M x.1 x.2
  have cmp : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have cont : ContinuousOn g B := by
    exact (continuous_snd.sub continuous_fst).continuousOn.div
      (continuous_const.sub ((continuous_star.comp continuous_fst).mul continuous_snd)).continuousOn
      fun x hx => Mden ((mem_closedBall_zero_iff.mp hx.1).trans_lt ro)
        (mem_closedBall_zero_iff.mp hx.2)
  have ap : ∀ᶠ i in l, ‖A i‖<r := pa.norm.eventually_lt_const ar
  have inF : ∀ᶠ i in l, ∀ x∈K, (A i,F i x)∈B := by
    filter_upwards [ap,bound] with i hi ok x hx
    exact ⟨mem_closedBall_zero_iff.mpr hi.le,mem_closedBall_zero_iff.mpr (ok x hx)⟩
  have inf (x) (hx:x∈K) : (a,f x)∈B :=
    ⟨mem_closedBall_zero_iff.mpr ar.le,mem_closedBall_zero_iff.mpr
      (le_of_tendsto ((pf.tendsto_at hx).norm) (bound.mono fun i h => h x hx))⟩
  have both : TendstoUniformlyOn (fun i x => (A i,F i x)) (fun x => (a,f x)) l K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp pf e ep,Metric.tendsto_nhds.mp pa e ep] with i h z x hx
    rw [Prod.dist_eq]
    exact max_lt (by simpa only [dist_comm a] using z) (h x hx)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually inF inf
    (cmp.uniformContinuousOn_of_continuous cont) both

theorem M_limit {ι : Type*} {l : Filter ι} {A Z : ι → ℂ} {a z : ℂ}
    (ha : ‖a‖<1) (hz : ‖z‖≤1) (ap : Tendsto A l (𝓝 a)) (zp : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => M (A i) (Z i)) l (𝓝 (M a z)) :=
  (zp.sub ap).div (tendsto_const_nhds.sub (((continuous_star.tendsto a).comp ap).mul zp))
    (Mden ha hz)

#print axioms M_uniform
#print axioms M_limit
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
