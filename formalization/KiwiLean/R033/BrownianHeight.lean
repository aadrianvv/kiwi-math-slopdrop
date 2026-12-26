import KiwiLean.R033.BrownianPath
import KiwiLean.P4a.MolchanScaling
/-! Genuine ordinary-Brownian sup heights on each complete dyadic noise
block. Their laws are identical at every block scale, with all moments
and a uniform positive fresh-block mass, on the very path driving the
Kac reference kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

def blockHeight (F:FBM (1/2)) (q:ℝ) (w:F.Ω):ℝ:=‖F.block q w‖/sqrt q
theorem blockHeight_meas (F:FBM (1/2)) (q:ℝ):Measurable (blockHeight F q):=
  ((F.block_measurable q).norm).div_const _
theorem blockHeight_nonneg (F:FBM (1/2)) (q:ℝ) (w:F.Ω):0≤blockHeight F q w:=
  div_nonneg (norm_nonneg _) (sqrt_nonneg _)
theorem blockHeight_law (F:FBM (1/2)) {q:ℝ} (pos:0<q):
    F.μ.map (blockHeight F q)=F.μ.map (fun w=>‖F.block 1 w‖):=by
  let f:=fun v:C(I,ℝ)=>‖v‖/sqrt q
  have mf:Measurable f:=continuous_norm.measurable.div_const _
  have g:Measurable (fun w:F.Ω=>(q^(1/2:ℝ)) •F.block 1 w):=(F.block_measurable 1).const_smul (q^(1/2:ℝ))
  have e:f∘(fun w:F.Ω=>(q^(1/2:ℝ)) •F.block 1 w)=fun w=>‖F.block 1 w‖:=by
    funext w
    simp only [Function.comp_apply,f,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)]
    rw [←Real.sqrt_eq_rpow]
    field_simp
  change F.μ.map (f∘F.block q)=_
  rw [←Measure.map_map mf (F.block_measurable q),KiwiLean.P4a.Molchan.block_law F (by norm_num) pos.le,
    Measure.map_map mf g,e]

theorem blockHeight_moment (F:FBM (1/2)) {q:ℝ} (pos:0<q) (m:ℕ):
    Integrable (fun w=>blockHeight F q w^m) F.μ ∧
    (∫w,blockHeight F q w^m ∂F.μ)=∫w,‖F.block 1 w‖^m ∂F.μ:=by
  let ν:=F.μ.map (fun w=>‖F.block 1 w‖)
  have nr:Measurable (fun w:F.Ω=>‖F.block 1 w‖):=(F.block_measurable 1).norm
  have pm:Measurable (fun x:ℝ=>x^m):=measurable_id.pow_const _
  have m1:Integrable (fun w=>‖F.block 1 w‖^m) F.μ:=by
    exact ((F.block_law 1).memLp (p:=(m:ENNReal)) (by simp)).integrable_norm_pow'
  have J:Integrable (fun x:ℝ=>x^m) ν:=(integrable_map_measure pm.aestronglyMeasurable nr.aemeasurable).2 m1
  have eq:=blockHeight_law F pos
  have J':Integrable (fun x:ℝ=>x^m) (F.μ.map (blockHeight F q)):=eq.symm ▸ J
  refine ⟨(integrable_map_measure pm.aestronglyMeasurable (blockHeight_meas F q).aemeasurable).1 J',?_⟩
  rw [←integral_map (blockHeight_meas F q).aemeasurable pm.aestronglyMeasurable,eq,integral_map nr.aemeasurable pm.aestronglyMeasurable]

theorem blockHeight_fresh_mass (F:FBM (1/2)):
    ∃D:ℕ,∀q:ℝ,0<q→0<F.μ.real {w|blockHeight F q w≤D}:=by
  let A:=fun n:ℕ=>{w:F.Ω|‖F.block 1 w‖≤(n:ℝ)}
  have ex:∃n:ℕ,0<F.μ (A n):=by
    by_contra! h
    have z: F.μ (⋃n,A n)=0:=measure_iUnion_null (fun n=>nonpos_iff_eq_zero.mp (h n))
    have U:(⋃n,A n)=univ:=by
      ext w
      exact ⟨fun _=>Set.mem_univ _,fun _=>mem_iUnion.mpr (exists_nat_ge ‖F.block 1 w‖)⟩
    rw [U,measure_univ] at z
    exact one_ne_zero z
  obtain ⟨n,hn⟩:=ex
  refine ⟨n,?_⟩
  intro q hq
  have eq:=blockHeight_law F hq
  have J:=congrArg (fun μ:Measure ℝ=>μ (Iic (n:ℝ))) eq
  rw [Measure.map_apply (blockHeight_meas F q) measurableSet_Iic,Measure.map_apply (F.block_measurable 1).norm measurableSet_Iic] at J
  exact ENNReal.toReal_pos (fun e=>hn.ne' (J.symm.trans e)) (measure_ne_top _ _)

theorem brownian_dyadic_profile (F:FBM (1/2)) {q:ℝ} (pos:0<q) (t:ℝ) (w:F.Ω):
    |brownianPulse F (show q≤q+q by linarith) t w|≤sqrt 2*blockHeight F q w*blockProfile (log q) t:=by
  have B:=brownianPulse_bound F (a:=q) (b:=q+q) (by linarith) t w
  have H:=normalized_pulse_bound pos t
  have G:=mul_le_mul_of_nonneg_right H (blockHeight_nonneg F q w)
  have E: sqrt q * blockHeight F q w=‖F.block q w‖:=by unfold blockHeight;field_simp
  calc _ ≤ pulse t q*‖F.block (q+q-q) w‖:=B
       _ = pulse t q*‖F.block q w‖:=congrArg (fun r:ℝ=>pulse t q*‖F.block r w‖) (by ring)
       _ = (pulse t q*sqrt q)*blockHeight F q w:=by rw [mul_assoc,E]
       _ ≤ _ :=by simpa only [mul_right_comm _ (blockProfile _ _)] using G
#print axioms blockHeight_law
#print axioms blockHeight_fresh_mass
#print axioms blockHeight_moment
#print axioms brownian_dyadic_profile
end KiwiLean.R033
