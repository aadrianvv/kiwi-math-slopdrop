import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import KiwiLean.R033.DistanceShells
/-! Width-uniform shell budgets underlying the passage from an algebraic
wall to a large exponentially decaying wall. Moving endpoints cost no
extra factor, and only the summable tail remains. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Real Filter Finset
open scoped Topology
def nearEnd (s c t:ℝ):ℝ:=min |t-s| |t-c|
theorem nearEnd_nonneg (s c t:ℝ):0≤nearEnd s c t:=le_min (abs_nonneg _) (abs_nonneg _)
def powerCoat (s c p D t:ℝ):ℝ:=D/(1+nearEnd s c t)^p
def expCoat (s c η D t:ℝ):ℝ:=D*exp (-η*nearEnd s c t)
def shellPrice (p D:ℝ)(j:ℕ):ℝ:=D/((j:ℝ)+1)^p
def cutShellPrice (p D:ℝ)(J j:ℕ):ℝ:=if J≤j then shellPrice p D j else 0
theorem shellPrice_nonneg {D:ℝ}(d:0≤D)(p:ℝ)(n:ℕ):0≤shellPrice p D n:=
  div_nonneg d (rpow_nonneg (by positivity) _)
theorem shellPrice_summable {p:ℝ}(pp:1<p)(D:ℝ):Summable (shellPrice p D):=by
  obtain H:=(_root_.summable_nat_add_iff (f:=fun i:ℕ=>1/(i:ℝ)^p) 1).2 (Real.summable_one_div_nat_rpow.mpr pp)
  change Summable (fun i:ℕ=>D/((i:ℝ)+1)^p)
  simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul] using H.mul_left D
theorem cutShellPrice_summable {p:ℝ}(pp:1<p)(D:ℝ)(J:ℕ):Summable (cutShellPrice p D J):=by
  apply (_root_.summable_nat_add_iff J).1
  simpa only [cutShellPrice,ite_eq_left (Nat.le_add_left _ _)] using
    (_root_.summable_nat_add_iff J).2 (shellPrice_summable pp D)
theorem cutShellPrice_vanishes {p:ℝ}(pp:1<p)(D:ℝ):
    Tendsto (fun J:ℕ=>∑'i:ℕ,cutShellPrice p D J i) atTop (𝓝 0):=by
  apply (_root_.tendsto_sum_nat_add (shellPrice p D)).congr
  intro J
  have E:=(cutShellPrice_summable pp D J).sum_add_tsum_nat_add J
  have first:(∑i∈range J,cutShellPrice p D J i)=0:=
    Finset.sum_eq_zero (fun i hi=>ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hi)))
  rw [first,zero_add] at E
  simpa only [cutShellPrice,ite_eq_left (Nat.le_add_left _ _)] using E
theorem powerCoat_cont (s c p D:ℝ):Continuous (powerCoat s c p D):=by
  have h:Continuous (nearEnd s c):=by unfold nearEnd;fun_prop
  have hp(t:ℝ):0<1+nearEnd s c t:=by have:=nearEnd_nonneg s c t;linarith
  exact continuous_const.div ((continuous_const.add h).rpow_const (fun t=>Or.inl (hp t).ne')) (fun t=>(rpow_pos_of_pos (hp t) _).ne')
theorem expCoat_cont (s c η D:ℝ):Continuous (expCoat s c η D):=by unfold expCoat nearEnd;fun_prop

theorem single_shell_bound {D p:ℝ}(d:0≤D)(pp:0≤p)(s t:ℝ):
    D/(1+|t-s|)^p≤shellPrice p D (distanceZone t s):=by
  have h:((distanceZone t s:ℕ):ℝ)≤|t-s|:=Nat.floor_le (abs_nonneg _)
  apply div_le_div_of_nonneg_left d (rpow_pos_of_pos (by positivity) _)
  exact rpow_le_rpow (by positivity) (by linarith only [h]) pp

theorem powerCoat_bound {D p:ℝ}(d:0≤D)(pp:0≤p)(s c t:ℝ):
    powerCoat s c p D t≤shellPrice p D (distanceZone t s)+shellPrice p D (distanceZone t c):=by
  rcases le_total |t-s| |t-c| with q|q
  · simpa only [powerCoat,nearEnd,min_eq_left q] using
      (single_shell_bound d pp s t).trans (le_add_of_nonneg_right (shellPrice_nonneg d p _))
  · simpa only [powerCoat,nearEnd,min_eq_right q] using
      (single_shell_bound d pp c t).trans (le_add_of_nonneg_left (shellPrice_nonneg d p _))

theorem power_excess_bound {D p η B₀:ℝ}(d:0≤D)(pp:0≤p)(ep:0≤η)(s c t:ℝ)(J:ℕ)
    (large:D*exp (η*((J:ℝ)+1))≤B₀):
    powerCoat s c p D t≤expCoat s c η B₀ t+cutShellPrice p D J (distanceZone t s)+cutShellPrice p D J (distanceZone t c):=by
  let v:=nearEnd s c t
  have v0:0≤v:=nearEnd_nonneg s c t
  have lp:0≤B₀:=(mul_nonneg d (exp_pos _).le).trans large
  have ep0:0≤expCoat s c η B₀ t:=mul_nonneg lp (exp_pos _).le
  have tails(j:ℕ):0≤cutShellPrice p D J j:=by unfold cutShellPrice;split <;>first|exact shellPrice_nonneg d _ _|exact le_rfl
  by_cases sm:v≤(J:ℝ)+1
  · have inv:1≤(1+v)^p:=one_le_rpow (by linarith only [v0]) pp
    have H:powerCoat s c p D t≤D:=div_le_self d inv
    have ht:D≤expCoat s c η B₀ t:=by
      have A:exp (η*v)≤exp (η*((J:ℝ)+1)):=exp_le_exp.mpr (mul_le_mul_of_nonneg_left sm ep)
      have B: D*exp (η*v)≤B₀:=(mul_le_mul_of_nonneg_left A d).trans large
      have E:(η*v)+ -η*v=0:=by ring
      have T:=mul_le_mul_of_nonneg_right B (exp_pos (-η*v)).le
      simpa only [mul_assoc,←exp_add,E,exp_zero,mul_one,expCoat,v] using T
    exact (H.trans ht).trans ((le_add_of_nonneg_right (tails _)).trans (le_add_of_nonneg_right (tails _)))
  · have S:((J:ℕ):ℝ)≤|t-s|:=by
      have h:v≤|t-s|:=min_le_left _ _;linarith only [h,lt_of_not_ge sm]
    have C:((J:ℕ):ℝ)≤|t-c|:=by
      have h:v≤|t-c|:=min_le_right _ _;linarith only [h,lt_of_not_ge sm]
    have sj:J≤distanceZone t s:=Nat.le_floor S
    have cj:J≤distanceZone t c:=Nat.le_floor C
    simpa only [cutShellPrice,ite_eq_left sj,ite_eq_left cj,add_assoc] using
      (powerCoat_bound d pp s c t).trans (le_add_of_nonneg_left ep0)
#print axioms cutShellPrice_vanishes
#print axioms power_excess_bound
end KiwiLean.R033
