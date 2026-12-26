import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! An arbitrary finite, possibly overlapping, measurable cover gives one
fixed finite-dimensional L² space for all tests. The approximating value on
each assigned cell comes from the full enlarged cell, not from dividing by
the possibly tiny mass of a disjoint piece. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set Filter
open scoped ENNReal Classical RealInnerProductSpace
variable {X ι:Type*} [MeasurableSpace X] [Fintype ι] [LinearOrder ι]
private def assignedCell (U:ι→Set X) (i:ι):Set X:=U i \ (⋃ (j : ι) (_ : j < i), U j)

theorem finite_cells_frame (ν:Measure X) [IsFiniteMeasure ν] (U:ι→Set X)
    (meas:∀i,MeasurableSet (U i)) (all:∀x,∃i,x∈U i):
    ∃ V:Submodule ℝ (Lp ℝ 2 ν),FiniteDimensional ℝ V ∧
      ∀(f:X→ℝ) (hf:MemLp f 2 ν) (m:ι→ℝ),
        ∃v∈V,‖hf.toLp f-v‖^2≤∑i,∫x in U i,(f x-m i)^2 ∂ν:=by
  classical
  let W:=assignedCell U
  have wm (i:ι):MeasurableSet (W i):=(meas i).diff (MeasurableSet.iUnion fun j:ι=>
    MeasurableSet.iUnion fun _ : j < i =>meas j)
  have ws (i:ι):W i⊆U i:=sdiff_subset
  have hit (x:X):∃i,x∈W i:=by
    let A:=Finset.univ.filter fun i=>x∈U i
    obtain ⟨j,hj⟩:=all x
    have ne:A.Nonempty:=⟨j,by simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using hj⟩
    let i:=A.min' ne
    have hi:i∈A:=A.min'_mem ne
    refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
    intro h
    obtain ⟨b,hb,xb⟩:=Set.mem_iUnion₂.mp h
    have bu:b∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,xb⟩
    exact (not_lt_of_ge (A.min'_le _ bu)) hb
  have uniq {i j:ι} {x:X} (hi:x∈W i) (hj:x∈W j):i=j:=by
    have excl {a b:ι} (ha:x∈W a) (hb:x∈W b) (lt:a<b):False:=
      hb.2 (Set.mem_iUnion₂.mpr ⟨a,lt,ha.1⟩)
    exact le_antisymm (le_of_not_gt (fun h=>excl hj hi h)) (le_of_not_gt (fun h=>excl hi hj h))
  let b:=fun i:ι=>indicatorConstLp 2 (wm i) (measure_ne_top ν _) (1:ℝ)
  let V:=Submodule.span ℝ (Set.range b)
  refine ⟨V,FiniteDimensional.span_of_finite ℝ (Set.finite_range b),?_⟩
  intro f hf m
  let v:=∑i,m i • b i
  have mem:v∈V:=V.sum_mem (fun i _=>V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
  refine ⟨v,mem,?_⟩
  let w:=fun i:ι=>(W i).indicator (fun x=>(f x-m i)^2)
  have wi (i:ι):Integrable (w i) ν:=((hf.sub (memLp_const (m i))).integrable_sq).indicator (wm i)
  have coeff (i:ι):∀ᵐx ∂ν,(m i • b i) x=m i*((W i).indicator (fun _=>1) x):=by
    filter_upwards [Lp.coeFn_smul (m i) (b i),show ⇑(b i)=ᵐ[ν] (W i).indicator (fun _=>1) from indicatorConstLp_coeFn] with x hx bx
    simp only [hx,Pi.smul_apply,smul_eq_mul,bx]
  have bev:∀ᵐx ∂ν,∀i,(m i • b i) x=m i*((W i).indicator (fun _=>1) x):=ae_all_iff.mpr coeff
  have aeq:(fun x=>((hf.toLp f-v) x)^2)=ᵐ[ν] fun x=>∑i,w i x:=by
    filter_upwards [hf.coeFn_toLp,Lp.coeFn_sub (hf.toLp f) v,Lp.coeFn_fun_finsetSum Finset.univ (fun i=>m i • b i),bev] with x fx sx vx bx
    have val:v x=∑i,m i*((W i).indicator (fun _=>1) x):=vx.trans (Finset.sum_congr rfl fun i _=>bx i)
    obtain ⟨j,hj⟩:=hit x
    have oth (i:ι) (neq:i≠j):x∉W i:=fun hi=>neq (uniq hi hj)
    have k1:v x=m j:=by
      rw [val,Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ ne
        simp [oth i ne]
      · simp
    rw [sx,Pi.sub_apply,fx,k1,Finset.sum_eq_single j]
    · simp [w,hj]
    · intro i _ ne
      simp [w,oth i ne]
    · simp
  have exactsq:‖hf.toLp f-v‖^2=∫x,((hf.toLp f-v) x)^2 ∂ν:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,pow_two]
  rw [exactsq,integral_congr_ae aeq,integral_finsetSum _ (fun i _=>wi i)]
  apply Finset.sum_le_sum
  intro i _
  rw [show (∫x,w i x ∂ν)=∫x in W i,(f x-m i)^2 ∂ν from integral_indicator (wm i)]
  exact setIntegral_mono_set ((hf.sub (memLp_const (m i))).integrable_sq.integrableOn)
    (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall fun _ hx=>ws i hx)

#print axioms finite_cells_frame
end KiwiLean.S0003
