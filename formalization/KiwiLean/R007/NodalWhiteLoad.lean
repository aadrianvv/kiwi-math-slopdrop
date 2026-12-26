import KiwiLean.R007.RawPositionSpan
import KiwiLean.R007.PositionTentNodal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
/-! A true finite sum of signed white-noise loads, with a global L²
interpolation bound and exact support in the observed interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal Topology

def nodalWhiteLoad (h:ℝ) (s:Finset ℤ) (f:ℝ→ℝ):Driving:=
  ∑ i∈s,(f ((i:ℝ)*h)/cellWeight h 0) • cellLoad ((i:ℝ)*h) h

theorem nodal_white_load_ae {h:ℝ} (hh:0≤h) (s:Finset ℤ) (f:ℝ→ℝ):
    ⇑(nodalWhiteLoad h s f)=ᵐ[volume] fun x=>nodalTent h x s (fun i=>f ((i:ℝ)*h)):=by
  let w:=fun i:ℤ=>f ((i:ℝ)*h)/cellWeight h 0
  let v:=fun i:ℤ=>cellLoad ((i:ℝ)*h) h
  have row (i:ℤ):⇑(w i • v i)=ᵐ[volume] fun x=>w i*cellWeight h (x-(i:ℝ)*h):=by
    filter_upwards [Lp.coeFn_smul (w i) (v i),cellLoad_ae hh ((i:ℝ)*h)] with x a b
    exact a.trans (congrArg (w i*·) b)
  filter_upwards [Lp.coeFn_finsetSum s (fun i=>w i•v i),ae_all_iff.mpr row] with x eq z
  change (∑i∈s,w i•v i) x=_
  rw [eq,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _;rw [z i];unfold w;ring

theorem nodal_white_in_span {a b h:ℝ} (hh:0≤h) (s:Finset ℤ) (f:ℝ→ℝ)
    (inside:∀i∈s,a≤(i:ℝ)*h-h ∧ (i:ℝ)*h+h≤b):
    nodalWhiteLoad h s f ∈ Submodule.span ℝ (compactCells a b):=by
  apply Submodule.sum_mem
  intro i hi;apply Submodule.smul_mem;apply Submodule.subset_span
  exact ⟨(i:ℝ)*h,h,hh,(inside i hi).1,(inside i hi).2,rfl⟩

theorem nodal_outside_cap {a b h x:ℝ} (s:Finset ℤ) (f:ℤ→ℝ)
    (inside:∀i∈s,a≤(i:ℝ)*h-h ∧ (i:ℝ)*h+h≤b) (hx:x∉Icc a b):
    nodalTent h x s f=0:=by
  apply Finset.sum_eq_zero
  intro i hi
  have l:=(inside i hi).1;have r:=(inside i hi).2
  have far:h≤|x-(i:ℝ)*h|:=by
    rcases not_and_or.mp hx with z|z
    · have le:x<a:=lt_of_not_ge z
      have n:h≤-(x-(i:ℝ)*h):=by linarith
      exact n.trans (by simpa only [abs_neg] using le_abs_self (-(x-(i:ℝ)*h)))
    · have le:b<x:=lt_of_not_ge z
      exact (by linarith :h≤x-(i:ℝ)*h).trans (le_abs_self _)
  rw [cell_weight_support far,zero_div,zero_mul]

/-- The factor on the right is fixed once the observed window is chosen. -/
theorem nodal_white_L2_error {a b h ω M:ℝ} (hh:0<h) (hω:0≤ω)
    (u:Driving) (f:ℝ→ℝ) (seen:⇑u=ᵐ[volume] f) (s:Finset ℤ) (hs:∀j∉s,f ((j:ℝ)*h)=0)
    (inside:∀i∈s,a≤(i:ℝ)*h-h ∧ (i:ℝ)*h+h≤b) (supp:∀x∉Icc a b,f x=0)
    (osc:∀x y,|x-y|≤h→|f x-f y|≤ω) (bounded:∀x,|f x|≤M):
    ‖nodalWhiteLoad h s f-u‖≤(ω+(1-1/cosh (h/4))*M)*
      ‖indicatorConstLp (μ:=volume) 2 (measurableSet_Icc (a:=a) (b:=b)) isCompact_Icc.measure_lt_top.ne (1:ℝ)‖:=by
  let q:=indicatorConstLp (μ:=volume) 2 (measurableSet_Icc (a:=a) (b:=b)) isCompact_Icc.measure_lt_top.ne (1:ℝ)
  have qi:⇑q=ᵐ[volume] (Icc a b).indicator (fun _=>1):=indicatorConstLp_coeFn
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (nodalWhiteLoad h s f) u,nodal_white_load_ae hh.le s f,seen,qi] with x H N F I
  change |(nodalWhiteLoad h s f-u) x|≤_*|q x|
  rw [H];change |nodalWhiteLoad h s f x-u x|≤_*|q x|
  rw [N,F,I]
  by_cases hx:x∈Icc a b
  · rw [indicator_of_mem hx,abs_one,mul_one];exact nodal_uniform_error hh hω f s hs osc bounded x
  · rw [indicator_of_notMem hx,nodal_outside_cap s _ inside hx,supp x hx,sub_zero,abs_zero,mul_zero]
#print axioms nodal_white_in_span
#print axioms nodal_white_L2_error
end KiwiLean.R007.Gaussian
