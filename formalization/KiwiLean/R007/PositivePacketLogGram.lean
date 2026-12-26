import KiwiLean.R007.PhysicalLogIsometry
import KiwiLean.R007.JointGramLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Change of variables on the ENTIRE joint physical record. In particular a
survival field and its arbitrary marked cell integrals may be carried together:
equality in law of the unmarked persistence processes alone does not justify
changing the packet of a coupled path. No nonsingularity of the evaluation
matrix and no special shape of the cell marks are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

theorem log_pull_mul (f g:ℝ→ℝ)(s:ℝ):
    logPull f s*logPull g s=Real.exp s • (f (Real.exp s)*g (Real.exp s)):=by
  change Real.exp (s/2)*_* (Real.exp (s/2)*_) = Real.exp s*(_*_)
  have E:Real.exp (s/2)*Real.exp (s/2)=Real.exp s:=by rw [←Real.exp_add];congr 1;ring
  calc
    _ = (Real.exp (s/2)*Real.exp (s/2))*(f (Real.exp s)*g (Real.exp s)) := by ring
    _ = _ := congrArg (fun c=>c*(f (Real.exp s)*g (Real.exp s))) E

theorem positive_pull_mem {f:ℝ→ℝ}(m:Measurable f)(h:MemLp f 2 volume):
    MemLp (logPull f) 2 volume:=by
  have B:Measurable (logPull f):=(by fun_prop : Measurable (fun s:ℝ=>Real.exp (s/2))).mul (m.comp Real.measurable_exp)
  apply (memLp_two_iff_integrable_sq B.aestronglyMeasurable).2
  have I:=((integrable_comp_exp (fun y=>f y^2)).2 ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h).integrableOn)
  apply I.congr
  exact Eventually.of_forall (fun s=>by simpa only [sq] using (log_pull_mul f f s).symm)

theorem positive_pull_gram {f g:ℝ→ℝ}(mf:Measurable f)(mg:Measurable g)
    (F:MemLp f 2 volume)(G:MemLp g 2 volume)(sf:∀x∉Ioi 0,f x=0):
    ⟪F.toLp f,G.toLp g⟫=⟪(positive_pull_mem mf F).toLp _,(positive_pull_mem mg G).toLp _⟫:=by
  rw [L2.inner_def,L2.inner_def]
  calc _=∫x,(Ioi (0:ℝ)).indicator (fun z=>f z*g z) x:=by
          apply integral_congr_ae
          filter_upwards [F.coeFn_toLp,G.coeFn_toLp] with x hf hg
          rw [Real.inner_apply,hf,hg]
          by_cases h:x∈Ioi (0:ℝ)
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h,sf x h];ring
       _=∫x in Ioi (0:ℝ),f x*g x:=integral_indicator measurableSet_Ioi
       _=∫s,Real.exp s • (f (Real.exp s)*g (Real.exp s)):=(integral_comp_exp _).symm
       _=_:=by
          apply integral_congr_ae
          filter_upwards [(positive_pull_mem mf F).coeFn_toLp,(positive_pull_mem mg G).coeFn_toLp] with s hf hg
          rw [Real.inner_apply,hf,hg,←log_pull_mul f g s]

theorem positive_packet_log_law {Ω Ω' ι:Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P:Measure Ω}{Q:Measure Ω'}{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}{I:Driving→ₗᵢ[ℝ]Lp ℝ 2 Q}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (ilaw:∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)
    (f:ι→ℝ→ℝ)(mf:∀i,Measurable (f i))(h:∀i,MemLp (f i) 2 volume)
    (s:∀i,∀x∉Ioi 0,f i x=0):
    IdentDistrib (fun w i=>J ((h i).toLp (f i)) w)
      (fun z i=>I ((positive_pull_mem (mf i) (h i)).toLp (logPull (f i))) z) P Q:=
  joint_gram_law law ilaw _ _ (fun i j=>positive_pull_gram (mf i) (mf j) (h i) (h j) (s i))
#print axioms positive_packet_log_law
end KiwiLean.R007.Gaussian
