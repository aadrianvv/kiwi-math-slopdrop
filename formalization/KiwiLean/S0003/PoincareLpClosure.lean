import KiwiLean.S0003.PoincareVarianceRead
import Mathlib.MeasureTheory.Function.L2Space
/-! Genuine L² closure of a smooth-core Poincaré inequality. The energy
need not converge for every approximating sequence; taking the infimum
over the closed energy graph still preserves the same gap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
variable {X:Type*} [MeasurableSpace X]

def constantOneL2 (ν:Measure X) [IsFiniteMeasure ν]:Lp ℝ 2 ν:=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) (1:ℝ)

theorem true_l2_variance (ν:Measure X) [IsFiniteMeasure ν] (vp:0<ν.real univ)
    (f:X→ℝ) (df:MemLp f 2 ν) (fi:Integrable f ν):
    (∫x,(f x-(∫z,f z ∂ν)/ν.real univ)^2 ∂ν)=
      ‖df.toLp f‖^2-(inner ℝ (constantOneL2 ν) (df.toLp f))^2/ν.real univ:=by
  have one:inner ℝ (constantOneL2 ν) (df.toLp f)=∫x,f x ∂ν:=by
    calc
      _=∫x in univ,df.toLp f x ∂ν:=L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ν univ) _
      _=_:=by rw [setIntegral_univ];exact integral_congr_ae df.coeFn_toLp
  have sq:‖df.toLp f‖^2=∫x,(f x)^2 ∂ν:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (df.coeFn_toLp.mono (fun x hx=>by simp only [hx,Real.inner_apply,pow_two]))
  rw [actual_deviation_read ν f fi df.integrable_sq,sq,one]
  field_simp [vp.ne']
  ring

def closedCoreCosts {V:Type*} [TopologicalSpace V] (G:Set (V×ℝ)) (v:V):Set ℝ:=
  {t|(v,t)∈closure G}

theorem actual_closed_core_gap (ν:Measure X) [IsFiniteMeasure ν] (A:Set (Lp ℝ 2 ν × ℝ))
    {g:ℝ} (core:∀z∈A,g*(‖z.1‖^2-(inner ℝ (constantOneL2 ν) z.1)^2/ν.real univ)≤z.2)
    (f:Lp ℝ 2 ν) (ad:(closedCoreCosts A f).Nonempty):
    g*(‖f‖^2-(inner ℝ (constantOneL2 ν) f)^2/ν.real univ)≤sInf (closedCoreCosts A f):=by
  have cc:IsClosed {z:Lp ℝ 2 ν × ℝ|g*(‖z.1‖^2-(inner ℝ (constantOneL2 ν) z.1)^2/ν.real univ)≤z.2}:=
    isClosed_le (by fun_prop) continuous_snd
  let good:Set (Lp ℝ 2 ν × ℝ):={z|g*(‖z.1‖^2-(inner ℝ (constantOneL2 ν) z.1)^2/ν.real univ)≤z.2}
  have sub:A⊆good:=by intro z hz;exact core z hz
  have large:closure A⊆good:=closure_minimal sub cc
  apply le_csInf ad
  intro t ht
  exact @large (f,t) ht

#print axioms true_l2_variance
#print axioms actual_closed_core_gap
end KiwiLean.S0003
