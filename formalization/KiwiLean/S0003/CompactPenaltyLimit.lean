import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Variational convergence of finite occupation penalties on a compact physical
sublevel. Only a genuine constraint minimizer has to be identified. No
pointwise boundary trace, differentiability of the penalty, or spectral input
is used. The output may forget the auxiliary epigraph height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter
open scoped Topology
variable {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]

theorem compact_finite_penalty_limit (K : Set X) (kc : IsCompact K)
    (F P : X → ℝ) (cf : Continuous F) (cp : Continuous P)
    (pn : ∀w∈K,0≤P w) (z : ℕ→X) (zk : ∀n,z n∈K) (C : ℝ)
    (cap : ∀n : ℕ,(n:ℝ)*P (z n)≤C)
    (minim : ∀(n:ℕ) (v:X),v∈K → P v=0 → F (z n)≤F v)
    (π : X→Y) (cπ : Continuous π) (y : Y)
    (unique : ∀w∈K,P w=0 → (∀v∈K,P v=0→F w≤F v) → π w=y) :
    Tendsto (fun n=>π (z n)) atTop (𝓝 y) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns nsTop
  obtain ⟨w,wk,φ,inc,lw⟩:=kc.tendsto_subseq (fun n=>zk (ns n))
  have lw' : Tendsto (fun n=>z (ns (φ n))) atTop (𝓝 w) := lw
  have Pzero : P w=0 := by
    by_contra bad
    have pos : 0<P w := lt_of_le_of_ne (pn w wk) (Ne.symm bad)
    have clocks : Tendsto (fun n=>(ns (φ n):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (nsTop.comp inc.tendsto_atTop)
    have blow := Filter.Tendsto.atTop_mul_pos pos clocks ((cp.tendsto w).comp lw')
    obtain ⟨j,hj⟩:=(blow.eventually_ge_atTop (C+1)).exists
    have hh : C+1≤(ns (φ j):ℝ)*P (z (ns (φ j))) := hj
    linarith [cap (ns (φ j))]
  have low : ∀v∈K,P v=0→F w≤F v := by
    intro v vk vz
    exact le_of_tendsto' ((cf.tendsto w).comp lw') (fun j=>minim (ns (φ j)) v vk vz)
  obtain e:=unique w wk Pzero low
  exact ⟨φ,e ▸ (cπ.tendsto w).comp lw'⟩

#print axioms compact_finite_penalty_limit
end KiwiLean.S0003

