import KiwiLean.R007.ExitCapTranslation
/-! Place errors in moving physical kernels on the same logarithmic white
sheet. Their norm is exactly their original compact physical L² error;
no comparison of scalar Gaussian variances can substitute for this in
a joint endpoint observable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology

def macroWhite {f:ℝ→ℝ}(me:Measurable f)(hp:MemLp f 2 volume):Driving:=
  (positive_pull_mem me hp).toLp (logPull f)

theorem macro_white_sub {f g:ℝ→ℝ}(mf:Measurable f)(mg:Measurable g)
    (F:MemLp f 2 volume)(G:MemLp g 2 volume):
    macroWhite mf F-macroWhite mg G=macroWhite (mf.sub mg) (F.sub G):=by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (macroWhite mf F) (macroWhite mg G),
    (positive_pull_mem mf F).coeFn_toLp,(positive_pull_mem mg G).coeFn_toLp,
    (positive_pull_mem (mf.sub mg) (F.sub G)).coeFn_toLp] with s D A B C
  rw [D,Pi.sub_apply]
  change ((positive_pull_mem mf F).toLp _) s-((positive_pull_mem mg G).toLp _) s=
    ((positive_pull_mem (mf.sub mg) (F.sub G)).toLp _) s
  rw [A,B,C]
  simp only [logPull,Pi.sub_apply,mul_sub]

theorem same_sheet_stencil_distance {f g:ℝ→ℝ}(mf:Measurable f)(mg:Measurable g)
    (F:MemLp f 2 volume)(G:MemLp g 2 volume)(R:ℝ){ε:ℝ}(ep:0≤ε)
    (sf:∀x∉Ioc ε 1,f x=0)(sg:∀x∉Ioc ε 1,g x=0):
    ‖whiteShift R (macroWhite mf F)-whiteShift R (macroWhite mg G)‖^2=
      ∫x in Ioc ε 1,(f x-g x)^2:=by
  have vanish (x:ℝ)(hx:x∉Ioc ε 1):(f-g) x=0:=by
    simp only [Pi.sub_apply,sf x hx,sg x hx,sub_self]
  have pos (x:ℝ)(hx:x∉Ioi 0):(f-g) x=0:=
    vanish x (fun y=>hx (ep.trans_lt y.1))
  rw [←map_sub,macro_white_sub]
  have H:=compact_exit_cap_energy (mf.sub mg) (F.sub G) R pos
  refine H.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>?_)).symm
  change (f x-g x)^2=0
  rw [sf x hx,sg x hx,sub_self,zero_pow (by decide:2≠0)]

theorem same_sheet_stencil_norm_limit {f:ℕ→ℝ→ℝ}{g:ℝ→ℝ}(mf:∀n,Measurable (f n))
    (mg:Measurable g)(F:∀n,MemLp (f n) 2 volume)(G:MemLp g 2 volume)(R:ℝ)
    {ε:ℝ}(ep:0≤ε)(sf:∀n x,x∉Ioc ε 1→f n x=0)(sg:∀x∉Ioc ε 1,g x=0)
    (H:Tendsto (fun n=>∫x in Ioc ε 1,(f n x-g x)^2) atTop (𝓝 0)):
    Tendsto (fun n=>‖whiteShift R (macroWhite (mf n) (F n))-whiteShift R (macroWhite mg G)‖)
      atTop (𝓝 0):=by
  have sq:Tendsto (fun n=>‖whiteShift R (macroWhite (mf n) (F n))-whiteShift R (macroWhite mg G)‖^2)
      atTop (𝓝 0):=H.congr fun n=>(same_sheet_stencil_distance (mf n) mg (F n) G R ep (sf n) sg).symm
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using sq.sqrt
#print axioms same_sheet_stencil_distance
#print axioms same_sheet_stencil_norm_limit
end KiwiLean.R007.Gaussian
