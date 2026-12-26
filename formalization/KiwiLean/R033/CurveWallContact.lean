import KiwiLean.R033.FreshContact
import KiwiLean.R007.PinConcavity
/-! Anti-grazing for an *arbitrary bounded-below* moving threshold on a
centered Gaussian block. There is no positivity assumption on the
threshold and no lower bound on the conditional density. Only positive
mass one unit below this same wall is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem gaussian_curve_shave {Ω ι:Type}[MeasurableSpace Ω][Countable ι]
    {W:Measure Ω}[IsProbabilityMeasure W]{X:ι→Ω→ℝ}(G:IsGaussianProcess X W)
    (m:∀i,Measurable (X i))(cen:∀i,(∫z,X i z ∂W)=0)(g:ι→ℝ){p e:ℝ}
    (pp:0<p)(floor:p≤W.real {z|∀i,X i z≤g i-1})(e0:0≤e)(e1:e≤1):
    W.real ({z|∀i,X i z≤g i}\{z|∀i,X i z≤g i-e})≤(-log p)*e:=by
  let A:=fun u:ℝ=>{z|∀i,X i z≤g i-u}
  have me(u:ℝ):MeasurableSet (A u):=by
    simp only [A,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i=>measurableSet_le (m i) measurable_const)
  have f1:W.real (A 0)≤1:=(measureReal_mono (subset_univ (A 0))).trans_eq probReal_univ
  have p1:p≤1:=floor.trans ((measureReal_mono (subset_univ (A 1))).trans_eq probReal_univ)
  have Z:=KiwiLean.R007.Gaussian.countable_gaussian_pl G m cen e0 (sub_nonneg.mpr e1)
      (by ring:e+(1-e)=1) (fun i=>g i-1) g
  have L:p^e*W.real (A 0)≤W.real (A e):=by
    change p^e*W.real (A 0)≤W.real {z|∀i,X i z≤g i-e}
    calc _ ≤ W.real (A 1)^e*W.real (A 0)^(1-e):=
               mul_le_mul (rpow_le_rpow pp.le floor e0) (self_le_rpow_of_le_one measureReal_nonneg f1 (by linarith)) measureReal_nonneg (rpow_nonneg measureReal_nonneg _)
         _ = W.real {z|∀i,X i z≤g i-1}^e*W.real {z|∀i,X i z≤g i}^(1-e):=by simp only [A,sub_zero]
         _ ≤ _:=by
             have E(i:ι):e*(g i-1)+(1-e)*g i=g i-e:=by ring
             simpa only [E] using Z
  have old:{z|∀i,X i z≤g i}=A 0:=by simp only [A,sub_zero]
  have sub:A e⊆A 0:=fun z h i=>(h i).trans (by linarith only [e0])
  rw [old,measureReal_sdiff sub (me e)]
  have price:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (log p*e)) (show 0≤W.real (A 0) from measureReal_nonneg)
  rw [←rpow_def_of_pos pp] at price
  have k:0≤(-log p)*e:=mul_nonneg (neg_nonneg.mpr (log_nonpos pp.le p1)) e0
  have cap:=mul_le_mul_of_nonneg_left f1 k
  nlinarith only [price,L,cap]

theorem gaussian_curve_null {Ω ι:Type}[MeasurableSpace Ω][Countable ι]
    {W:Measure Ω}[IsProbabilityMeasure W]{X:ι→Ω→ℝ}(G:IsGaussianProcess X W)
    (m:∀i,Measurable (X i))(cen:∀i,(∫z,X i z ∂W)=0)(g:ι→ℝ)
    (pf:0<W.real {z|∀i,X i z≤g i-1}):W (touchesWall X g)=0:=by
  let p:=W.real {z|∀i,X i z≤g i-1}
  have H(n:ℕ):W.real (touchesWall X g)≤(-log p)*(1/((n:ℝ)+1)):=by
    apply (measureReal_mono (fun z hz=>⟨hz.1,hz.2 n⟩ :
      touchesWall X g⊆{z|∀i,X i z≤g i}\{z|∀i,X i z≤g i-1/((n:ℝ)+1)})).trans
    apply gaussian_curve_shave G m cen g pf (le_refl p) (by positivity)
    apply (div_le_one (by positivity)).2;linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have T:Tendsto (fun n:ℕ=>(-log p)*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-log p)
  exact (measureReal_eq_zero_iff).mp (le_antisymm (ge_of_tendsto' T H) measureReal_nonneg)
#print axioms gaussian_curve_shave
#print axioms gaussian_curve_null
end KiwiLean.R033
