import KiwiLean.R404.Dec23FisherCentralSpatial
import KiwiLean.R404.Dec23PhysicalVolumeFourier
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest

/-! No NearCriticalSpatialPath, pivotal stability, macroscopic limit or local law is
assumed. The arbitrary p(R) observations here only have to fit in the central moving
window. Every forward difference freezes this actual p across its discrete stencil. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open RectangleCrossing
open Set Filter MeasureTheory Real
open KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem moving_fisher_geometry_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (p:ℝ→Icc (0:ℝ) 1)
    (tiny:Tendsto (fun R:ℝ => sizeObservationScale (observationArea (803*⌊R⌋₊))*|2*(p R:ℝ)-1|) atTop (𝓝 0)) :
    FisherGeometry p := by
  obtain ⟨e,K,k,a,ep,Kp,kp,ap,a1,L,W⟩:=moving_fisher_all_shells_from_disk hc lim
  have large:∀ᶠ R:ℝ in atTop,L≤⌊R⌋₊:=tendsto_nat_floor_atTop.eventually_ge_atTop _
  have gN:Tendsto (fun R:ℝ => observationArea (803*⌊R⌋₊)) atTop atTop:=
    tendsto_atTop_mono (fun R=>(by omega:⌊R⌋₊≤3*(803*⌊R⌋₊)).trans (three_le_area _)) tendsto_nat_floor_atTop
  have g:Tendsto (fun R:ℝ=>(observationArea (803*⌊R⌋₊):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp gN
  have obs:∀ᶠ R:ℝ in atTop,1≤sizeObservationScale (observationArea (803*⌊R⌋₊)):=by
    filter_upwards [g.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp g).eventually_ge_atTop 1] with R hn hg
    let N:ℕ:=observationArea (803*⌊R⌋₊)
    have hN:1≤(N:ℝ):=hn
    have hlog:1≤Real.log (N:ℝ):=hg
    have root:=Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hN hlog)
    rw [Real.sqrt_one] at root
    exact root
  refine ⟨K,k,a^4,a,a^4,a^4,a,1/4,Kp.le,kp,pow_pos ap _,ap,a1,pow_pos ap _,pow_pos ap _,ap,by norm_num,?_⟩
  filter_upwards [large,obs,tiny.eventually (eventually_lt_nhds ep),tiny.eventually (eventually_lt_nhds (by norm_num:(0:ℝ)<1/2))] with R big ob sm smh
  have bias:|2*(p R:ℝ)-1|≤1/2:=(le_mul_of_one_le_left (abs_nonneg _) ob).trans smh.le
  obtain ⟨b₁,b₂⟩:=abs_le.mp bias
  refine ⟨by linarith only [b₁],by linarith only [b₂],?_⟩
  intro s sp room
  have cut:s≤⌊R⌋₊:=Nat.le_floor ((show (s:ℝ)≤((4*s:ℕ):ℝ) by exact_mod_cast (show s≤4*s by omega)).trans room)
  exact W _ big _ sm.le s sp cut

/-- All orders, uniformly for the full upper cardinality range beyond a fixed
multiple of R^(91/48); this goes beyond the compact volume window. -/
theorem moving_local_difference_upper_tail {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (p:ℝ→Icc (0:ℝ) 1)
    (tiny:Tendsto (fun R:ℝ => sizeObservationScale (observationArea (803*⌊R⌋₊))*|2*(p R:ℝ)-1|) atTop (𝓝 0))
    (j:ℕ) {a:ℝ} (ha:0<a):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop, ∀ n:ℕ, ⌊R^volumeExponent*a⌋₊≤n →
      R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass (p R)) n|≤B := by
  have sides : ∀ s:ℕ,0<s→CrosscutTwoSides s := fun _ hs r=>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  exact physical_fisher_upper_volume simpleOuterFaceBoundary sides p (moving_fisher_geometry_from_disk hc lim p tiny) j ha

/-- Actual n-th probability, with no interpolation or moving-p finite difference. -/
theorem moving_local_difference_upper_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (p:ℝ→Icc (0:ℝ) 1)
    (tiny:Tendsto (fun R:ℝ => sizeObservationScale (observationArea (803*⌊R⌋₊))*|2*(p R:ℝ)-1|) atTop (𝓝 0)) (j:ℕ):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(1+5/91+(j:ℝ))*|diff j (fullVolumeMass (p ((n:ℝ)^(1/volumeExponent)))) n|≤B:=by
  have sides : ∀ s:ℕ,0<s→CrosscutTwoSides s := fun _ hs r=>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  exact physical_fisher_cardinal_difference simpleOuterFaceBoundary sides p (moving_fisher_geometry_from_disk hc lim p tiny) j

#print axioms moving_fisher_geometry_from_disk
#print axioms moving_local_difference_upper_tail
#print axioms moving_local_difference_upper_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
