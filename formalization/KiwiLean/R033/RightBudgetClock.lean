import KiwiLean.R033.PrefixCutGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Removing the sparse dyadic grid leaves (1+log h)^(-γ/2), which tends to
zero through all integer degrees, not only along powers of two. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter Set Real
open scoped Topology
theorem prefixCover_tendsto:Tendsto prefixCover atTop atTop:=by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (firstDyadSite i+1)] with h hh
  by_contra! less
  have t: h≤firstDyadSite i:=(prefixCover_large h).trans (firstDyad_strict.monotone less.le)
  omega
theorem evenQuarter_tendsto:Tendsto (fun n:ℕ=>2*(n/4)) atTop atTop:=by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (4*j)] with n hn
  omega
theorem right_budget_clock {p:ℝ}(hp:0<p)(C:ℝ):
    Tendsto (fun n:ℕ=>C/(((prefixCover (2*(n/4))-1:ℕ):ℝ)+1)^p) atTop (𝓝 0):=by
  have shift:Tendsto (fun n:ℕ=>n-1) atTop atTop:=by
    apply tendsto_atTop.2;intro k
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    omega
  have S: Tendsto (fun n:ℕ=>((prefixCover (2*(n/4))-1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (shift.comp (prefixCover_tendsto.comp evenQuarter_tendsto))
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp (tendsto_atTop_add_const_right _ _ S))
#print axioms right_budget_clock
end KiwiLean.R033
