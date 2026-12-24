import KiwiLean.R033.CltInput
import KiwiLean.R033.FourthGroup
import Mathlib.Probability.HasLawExists
/-! Genuine fourth-moment control of the standardized iid convolution
law, with no bound assumed on its normalized group sums. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory
theorem normalized_fourth (ν:Measure ℝ) [IsProbabilityMeasure ν] {n:ℕ}(hn:0<n)
    (V:MemLp (fun z:ℝ=>z) 4 ν) (m1:(∫z,z ∂ν)=0) (m2:(∫z,z^2 ∂ν)=1):
    MemLp (fun z:ℝ=>z) 4 (normalizedSum ν n) ∧
    (∫z,z^4 ∂normalizedSum ν n) ≤ (∫z,z^4 ∂ν)/(n:ℝ)+3:=by
  obtain ⟨Ω,mΩ,P,X,ma,law,ind,p⟩:=exists_iid ℕ ν
  let _:=mΩ
  let _:=p
  let S:=fun w=>pref (fun j=>X j w) n
  let R:=fun w=>S w/√(n:ℝ)
  have Se(w:Ω):S w=(∑j∈range n,X j) w:=by simp [S,pref,Finset.sum_apply]
  have s4:MemLp S 4 P:=by
    apply (memLp_finsetSum' (range n) (fun j _=>(law j).memLp V)).ae_eq
    filter_upwards [] with w; exact (Se w).symm
  have r4:MemLp R 4 P:=by simpa only [R,div_eq_mul_inv] using s4.mul_const (√(n:ℝ))⁻¹
  have aLaw:=finite_sum_hasLaw ν X ind ma law (range n)
  simp only [card_range] at aLaw
  have sLaw:HasLaw S (iidSumLaw ν n) P:=aLaw.congr (ae_of_all _ Se)
  have divLaw:HasLaw (fun z:ℝ=>z/√(n:ℝ)) (normalizedSum ν n) (iidSumLaw ν n):=hasLaw_map (by fun_prop)
  have rLaw:HasLaw R (normalizedSum ν n) P:=divLaw.fun_comp sLaw
  have norm4:MemLp (fun z:ℝ=>z) 4 (normalizedSum ν n):=by
    rw [←rLaw.map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id rLaw.aemeasurable).2 r4
  have mz(j:ℕ):P[X j]=0:=(law j).integral_eq.trans m1
  have v(j:ℕ):(∫w,X j w^2 ∂P)=1:=((law j).integral_comp (f:=fun z:ℝ=>z^2) (by fun_prop)).trans m2
  have f(j:ℕ):(∫w,X j w^4 ∂P)=∫z,z^4 ∂ν:=(law j).integral_comp (f:=fun z:ℝ=>z^4) (by fun_prop)
  have b:=iid_group_fourth ind ma (fun j=>(law j).memLp V) mz v (fun j=>(f j).le) n
  have eq:(∫z,z^4 ∂normalizedSum ν n)=(∫w,S w^4 ∂P)/(n:ℝ)^2:=by
    rw [←rLaw.integral_comp (f:=fun z:ℝ=>z^4) (by fun_prop)]
    change (∫w,(S w/√(n:ℝ))^4 ∂P)=_
    simp only [div_pow,integral_div]
    rw [show (√(n:ℝ))^4=((√(n:ℝ))^2)^2 by ring,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨norm4,?_⟩
  rw [eq]
  have np:0<(n:ℝ):=by exact_mod_cast hn
  calc _ ≤ ((n:ℝ)*(∫z,z^4 ∂ν)+3*(n:ℝ)^2)/(n:ℝ)^2:=
         div_le_div_of_nonneg_right b (sq_nonneg _)
       _ = _ :=by field_simp [np.ne']
#print axioms normalized_fourth
end KiwiLean.R033
