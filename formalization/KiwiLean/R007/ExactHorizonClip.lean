import KiwiLean.R007.ExactTemperatureBernstein
import KiwiLean.R007.HistogramLaws
/-! Change the Durfee-side horizon by a short terminal strip. Symmetric
clipping preserves zero means for the two true (possibly inhomogeneous)
geometric wings. This costs a single tail bill for the entire strip
and a variance-scale Chernoff bill for every normalized cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Classical

def shellLaw {m:ℕ} (ν:Fin m→Measure ℕ) := Measure.pi fun i=>(ν i).prod (ν i)
instance {m:ℕ} (ν:Fin m→Measure ℕ) [∀i,IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (shellLaw ν) :=by unfold shellLaw;infer_instance

def clip (L:ℕ) (x:ℕ) : ℝ := ((min L x:ℕ):ℝ)/L
theorem clip_mem (L x:ℕ) : clip L x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases z:L=0
  · simp [clip,z]
  refine ⟨by unfold clip;positivity,?_⟩
  apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero z : 0<(L:ℝ))).mpr
  exact_mod_cast min_le_left L x

def cletter (L:ℕ) (w:ℝ) (z:ℕ×ℕ) := w*(clip L z.2-clip L z.1)
theorem csmall {w:ℝ} (L:ℕ) (ww:|w|≤1) (z:ℕ×ℕ) : |cletter L w z|≤1 :=by
  unfold cletter;rw [abs_mul]
  have C:|clip L z.2-clip L z.1|≤1:=abs_le.mpr ⟨by linarith only [(clip_mem L z.2).1,(clip_mem L z.1).2],
    by linarith only [(clip_mem L z.1).1,(clip_mem L z.2).2]⟩
  simpa only [one_mul] using mul_le_mul ww C (abs_nonneg _) zero_le_one

theorem clip_mgf {m:ℕ} (ν:Fin m→Measure ℕ) [∀i,IsProbabilityMeasure (ν i)]
    (L:ℕ) (w:Fin m→ℝ) (ww:∀i,|w i|≤1) {t:ℝ} (pos:0≤t) (bound:t≤1/4) (u:ℝ) :
    (shellLaw ν).real {z | u ≤ ∑i, cletter L (w i) (z i)} ≤ exp (-t*u+t^2*m) := by
  let X(i:Fin m)(z:Fin m→ℕ×ℕ):=cletter L (w i) (z i)
  have I(i:Fin m):MeasurePreserving (Function.eval i) (shellLaw ν) ((ν i).prod (ν i)) :=measurePreserving_eval _ i
  have B(i:Fin m)(z:Fin m→ℕ×ℕ):|X i z|≤1:=csmall L (ww i) _
  have zm (i:Fin m):(∫z,X i z ∂shellLaw ν)=0 :=by
    change (∫z,(cletter L (w i) ∘ Function.eval i) z ∂shellLaw ν)=0
    rw [(I i).hasLaw.integral_comp (f:=cletter L (w i)) (measurable_of_countable _).aestronglyMeasurable]
    have ci:Integrable (clip L) (ν i):=(integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ (fun x=>by rw[Real.norm_eq_abs,abs_of_nonneg (clip_mem L x).1];exact (clip_mem L x).2))
    unfold cletter
    rw [integral_const_mul,integral_sub (ci.comp_snd _) (ci.comp_fst _),integral_fun_snd,integral_fun_fst,sub_self,mul_zero]
  have V(i:Fin m):(∫z,(X i z)^2 ∂shellLaw ν)≤1:=by
    have Xp:MemLp (X i) 2 (shellLaw ν):=memLp_of_bounded (ae_of_all _ (fun z=>abs_le.mp (B i z)))
      ((measurable_of_countable (cletter L (w i))).comp (measurable_pi_apply i)).aestronglyMeasurable _
    have P:=integral_mono Xp.integrable_sq (integrable_const (1:ℝ)) (fun z=>by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (X i z)) (B i z) 2)
    simpa using P
  have ind:iIndepFun X (shellLaw ν):=iIndepFun_pi (X:=fun i=>cletter L (w i)) (fun i=>(measurable_of_countable _).aemeasurable)
  have e:=finite_upper_price X (fun _=>1)
    (fun i=>(measurable_of_countable (cletter L (w i))).comp (measurable_pi_apply i)) ind
    (fun i=>ae_of_all _ (fun z=>(B i z).trans (by norm_num))) zm V pos bound u
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using e

theorem shell_bad_price {m:ℕ} (ν:Fin m→Measure ℕ) [∀i,IsProbabilityMeasure (ν i)]
    (L:ℕ) {r:ℝ} (tail:∀i,(ν i).real (Ici L)≤r) :
    (shellLaw ν).real {z|∃i:Fin m,L≤(z i).1 ∨ L≤(z i).2}≤2*m*r :=by
  let B(i:Fin m):Set (Fin m→ℕ×ℕ):={z| L≤(z i).1 ∨ L≤(z i).2}
  have E(i:Fin m):(shellLaw ν).real (B i)≤2*r :=by
    let pp:MeasurePreserving (Function.eval i) (shellLaw ν) ((ν i).prod (ν i)):=measurePreserving_eval _ _
    let U:Set ℕ:=Ici L
    let S:Set (ℕ×ℕ):=Prod.fst ⁻¹' U ∪ Prod.snd ⁻¹' U
    have eq:B i=Function.eval i ⁻¹' S:=rfl
    rw[eq,measureReal_def,pp.measure_preimage (Set.to_countable S).measurableSet.nullMeasurableSet,←measureReal_def]
    have p1:MeasurePreserving Prod.fst ((ν i).prod (ν i)) (ν i):=measurePreserving_fst
    have p2:MeasurePreserving Prod.snd ((ν i).prod (ν i)) (ν i):=measurePreserving_snd
    have h1:=congrArg ENNReal.toReal (p1.measure_preimage (Set.to_countable U).measurableSet.nullMeasurableSet)
    have h2:=congrArg ENNReal.toReal (p2.measure_preimage (Set.to_countable U).measurableSet.nullMeasurableSet)
    apply (measureReal_union_le _ _).trans
    change ((ν i).prod (ν i)).real (Prod.fst ⁻¹' U)=(ν i).real U at h1
    change ((ν i).prod (ν i)).real (Prod.snd ⁻¹' U)=(ν i).real U at h2
    rw [h1,h2];linarith only [tail i]
  rw[show {z|∃i:Fin m,L≤(z i).1 ∨ L≤(z i).2}=⋃i,B i by ext z;simp[B]]
  apply (measureReal_iUnion_fintype_le B).trans ((sum_le_sum (fun i _=>E i)).trans_eq ?_)
  simp;ring

#print axioms clip_mgf
#print axioms shell_bad_price
end KiwiLean.R007.BlockFourier.Temperature
