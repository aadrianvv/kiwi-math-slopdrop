module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Filter Set
open scoped Classical Topology BigOperators

variable {I : Type*} [Fintype I]

/-- A boundary-vanishing objective gives a supporting price vector while
retaining strictly positive coordinate slack. -/
theorem convex_log_barrier_prices {S : Set ((I→ℝ)×ℝ)} (hk : IsCompact S) (hv : Convex ℝ S)
    (witness : ∃ x∈S,∀ i,1 < x.1 i) :
    ∃ x∈S, (∀ i,1 < x.1 i) ∧ ∀ y∈S,
      y.2+∑ i,(y.1 i-x.1 i)/(x.1 i-1)≤x.2 := by
  let K : Set ((I→ℝ)×ℝ) := S ∩ ⋂ i,{x | 1≤x.1 i}
  let f (x : (I→ℝ)×ℝ) := Real.exp x.2 * ∏ i,(x.1 i-1)
  have hc : IsClosed (⋂ i,{x : (I→ℝ)×ℝ | 1≤x.1 i}) :=
    isClosed_iInter fun i=>isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  have hiK : IsCompact K := hk.inter_right hc
  obtain ⟨z,hz,hzp⟩ := witness
  have zh : z∈K := ⟨hz,mem_iInter.mpr (fun i=>(hzp i).le)⟩
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmax⟩ := hiK.exists_isMaxOn ⟨z,zh⟩ cf.continuousOn
  have fz : 0<f z := mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _=>sub_pos.mpr (hzp i))
  have fx := fz.trans_le (hmax zh)
  have xp (i : I) : 1 < x.1 i := by
    have H := mem_iInter.mp hx.2 i
    by_contra! h
    have eq : x.1 i-1=0 := by
      change 1≤x.1 i at H
      linarith
    have P : (∏ j,(x.1 j-1))=0 := Finset.prod_eq_zero (f:=fun j=>x.1 j-1) (Finset.mem_univ i) eq
    unfold f at fx
    rw [P,mul_zero] at fx
    exact (lt_irrefl _) fx
  refine ⟨x,hx.1,xp,?_⟩
  intro y hy
  let p (t : ℝ) : (I→ℝ)×ℝ := x+t • (y-x)
  let a (i : I) (t : ℝ) := x.1 i-1+t*(y.1 i-x.1 i)
  let b (t : ℝ) := x.2+t*(y.2-x.2)
  let g (t : ℝ) := b t+∑ i,Real.log (a i t)
  have pa (t : ℝ) (i : I) : (p t).1 i-1=a i t := by
    change x.1 i+t*(y.1 i-x.1 i)-1=_
    unfold a; ring
  have pb (t : ℝ) : (p t).2=b t := rfl
  have pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,0 < a i t := by
    apply Filter.eventually_all.mpr
    intro i
    have H : Continuous (a i) := by unfold a; fun_prop
    apply H.continuousAt.eventually (p:=fun r=>0<r)
    apply lt_mem_nhds
    simpa [a] using sub_pos.mpr (xp i)
  have r₀ : p 0=x := by simp [p]
  have fd (t : ℝ) (hh : ∀ i,0<a i t) : Real.exp (g t)=f (p t) := by
    change Real.exp (b t+∑ i,Real.log (a i t))=Real.exp (p t).2*∏ i,((p t).1 i-1)
    rw [Real.exp_add,Real.exp_sum,pb]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [pa,Real.exp_log (hh i)]
  have t₀ : ∀ i,0<a i 0 := fun i=>by simpa [a] using sub_pos.mpr (xp i)
  have hlocal : IsLocalMaxOn g (Ici 0) 0 := by
    have H₁ : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, t∈Ici 0 := self_mem_nhdsWithin
    have H₂ : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, t<1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    have H₃ : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, ∀ i,0<a i t := nhdsWithin_le_nhds pos
    filter_upwards [H₁,H₂,H₃] with t ht ht' hz
    have pp : p t=(1-t) • x+t • y := by unfold p; module
    have pm : p t∈S := pp.symm ▸ hv hx.1 hy (by linarith) ht (by ring)
    have hK : p t∈K := ⟨pm,mem_iInter.mpr fun i=>by
      change 1≤(p t).1 i
      have H := hz i
      rw [←pa] at H
      linarith⟩
    exact Real.exp_le_exp.mp (by rw [fd t hz,fd 0 t₀,r₀]; exact hmax hK)
  have derivLin (c d : ℝ) : HasDerivAt (fun t : ℝ=>c+t*d) d 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const d).const_add c)
  have dg : HasDerivAt g (y.2-x.2+∑ i,(y.1 i-x.1 i)/(x.1 i-1)) 0 := by
    apply (derivLin _ _).add
    apply HasDerivAt.fun_sum
    intro i _
    have H := (Real.hasDerivAt_log (x:=a i 0) (t₀ i).ne').comp 0
      (show HasDerivAt (a i) (y.1 i-x.1 i) 0 from derivLin _ _)
    simpa [Function.comp_def,a,div_eq_mul_inv,mul_comm] using H
  have hc₀ : (1:ℝ)∈posTangentConeAt (Ici 0 : Set ℝ) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc zero_le_one]
    exact Icc_subset_Ici_self
  have HH := hlocal.hasFDerivWithinAt_nonpos dg.hasFDerivAt.hasFDerivWithinAt hc₀
  change (1:ℝ) • (y.2-x.2+∑ i,(y.1 i-x.1 i)/(x.1 i-1)) ≤ 0 at HH
  rw [one_smul] at HH
  linarith

#print axioms convex_log_barrier_prices
end KiwiLean.Speyer.Structure.Penultimate
