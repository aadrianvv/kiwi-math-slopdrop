import KiwiLean.R033.GroupResidualMax
/-! Restoring the raw (possibly heavy-tailed) increments at every prefix.
This operates on the original joint finite vectors, whose dependence
across the two sides can be arbitrary; no fourth moment of the raw
coefficient law and no new noise after conditioning are assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory
def finiteGap {n:ℕ}(u v:Fin n→ℝ):ℝ:=(runAbs (zeroExtend (fun j=>u j-v j)) n)^2

variable {Ω:Type*} [MeasurableSpace Ω]{P:Measure Ω}
theorem zeroExtend_lp {n:ℕ}{u:Ω→Fin n→ℝ}{p:ℝ≥0∞}
    (h:∀j,MemLp (fun w=>u w j) p P)(i:ℕ):MemLp (fun w=>zeroExtend (u w) i) p P:=by
  by_cases hi:i<n
  · simpa only [zeroExtend,dite_eq_left hi] using h (⟨i,hi⟩:Fin n)
  · simp only [zeroExtend,dite_eq_right hi];exact MemLp.zero
theorem finiteGap_integrable {n:ℕ}(u v:Ω→Fin n→ℝ)(mu:Measurable u)(mv:Measurable v)
    (hu:∀j,MemLp (fun w=>u w j) 2 P)(hv:∀j,MemLp (fun w=>v w j) 2 P):
    Integrable (fun w=>finiteGap (u w) (v w)) P:=by
  let d:=fun (w:Ω)(j:Fin n)=>u w j-v w j
  have md:Measurable d:=Measurable.of_eval (fun j=>((measurable_pi_apply j).comp mu).sub ((measurable_pi_apply j).comp mv))
  have di(j:ℕ):Measurable (fun w=>zeroExtend (d w) j):=(zeroExtend_meas j).comp md
  have lp(j:ℕ):MemLp (fun w=>zeroExtend (d w) j) 2 P:=zeroExtend_lp (u:=d) (fun k=>(hu k).sub (hv k)) j
  exact (runAbs_memLp di lp n).integrable_sq

theorem finiteGap_triangle {n:ℕ}(u v t:Fin n→ℝ):
    finiteGap u v≤2*finiteGap u t+2*finiteGap t v:=by
  have ext(a b:Fin n→ℝ):(fun j=>zeroExtend a j-zeroExtend b j)=zeroExtend (fun j=>a j-b j):=by
    funext j;by_cases hj:j<n
    · simp only [zeroExtend,dite_eq_left hj]
    · simp only [zeroExtend,dite_eq_right hj,sub_self]
  simpa only [finiteGap,ext] using combine_run_errors (zeroExtend u) (zeroExtend v) (zeroExtend t) n

theorem restore_finite_raw [IsProbabilityMeasure P] {n:ℕ}
    (ν:Measure ℝ)[IsProbabilityMeasure ν](u v:Ω→Fin n→ℝ)
    (U:MeasurePreserving u P (Measure.pi (fun _:Fin n=>ν)))(mv:Measurable v)
    (x2:MemLp (fun x:ℝ=>x) 2 ν)(hu0:(∫x,x ∂ν)=0)(v2:∀j,MemLp (fun w=>v w j) 2 P)
    (Z:ℝ→ℝ)(mz:Measurable Z)(z2:MemLp Z 2 ν)(hz0:(∫x,Z x ∂ν)=0):
    (∫w,finiteGap (u w) (v w) ∂P) ≤
      8*(n:ℝ)*(∫x,(x-Z x)^2 ∂ν)+2*(∫w,finiteGap (fun j=>Z (u w j)) (v w) ∂P):=by
  let t:=fun (w:Ω)(j:Fin n)=>Z (u w j)
  let D:=fun x:ℝ=>x-Z x
  have Dt:MemLp D 2 ν:=x2.sub z2
  have dm:Measurable D:=measurable_id.sub mz
  have d0:(∫x,D x ∂ν)=0:=by
    rw [show (∫x,D x ∂ν)=_ from integral_sub (x2.integrable (by norm_num)) (z2.integrable (by norm_num)),hu0,hz0,sub_self]
  have A:=finite_group_max_energy ν n D dm Dt d0
  let f:=fun z:Fin n→ℝ=>(runAbs (zeroExtend (fun k:Fin n=>D (z k))) n)^2
  have md:Measurable (fun z:Fin n→ℝ=>fun k:Fin n=>D (z k)):=Measurable.of_eval (fun k=>dm.comp (measurable_pi_apply k))
  have me:Measurable (fun z:Fin n→ℝ=>zeroExtend (fun k:Fin n=>D (z k))):=Measurable.of_eval (fun j=>(zeroExtend_meas j).comp md)
  have mf:Measurable f:=((runAbs_meas n).comp me).pow_const 2
  have R:(∫w,finiteGap (u w) (t w) ∂P)≤4*(n:ℝ)*(∫x,(x-Z x)^2 ∂ν):=
    (U.hasLaw.integral_comp (f:=f) mf.aestronglyMeasurable).le.trans A.2
  have co(j:Fin n):MeasurePreserving (fun w=>u w j) P ν:=(measurePreserving_eval _ j).comp U
  have u2(j:Fin n):MemLp (fun w=>u w j) 2 P:=x2.comp_measurePreserving (co j)
  have t2(j:Fin n):MemLp (fun w=>t w j) 2 P:=z2.comp_measurePreserving (co j)
  have mt:Measurable t:=Measurable.of_eval (fun j=>mz.comp (co j).measurable)
  have a:=finiteGap_integrable u t U.measurable mt u2 t2
  have b:=finiteGap_integrable t v mt mv t2 v2
  have c:=finiteGap_integrable u v U.measurable mv u2 v2
  have F:=integral_mono c ((a.const_mul 2).add (b.const_mul 2)) (fun w=>finiteGap_triangle (u w) (v w) (t w))
  change _≤∫w,2*finiteGap (u w) (t w)+2*finiteGap (t w) (v w) ∂P at F
  rw [integral_add (a.const_mul 2) (b.const_mul 2),integral_const_mul,integral_const_mul] at F
  change _≤8*(n:ℝ)*(∫x,(x-Z x)^2 ∂ν)+2*(∫w,finiteGap (t w) (v w) ∂P)
  linarith only [F,R]
#print axioms restore_finite_raw
end KiwiLean.R033
