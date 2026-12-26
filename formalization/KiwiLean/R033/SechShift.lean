import KiwiLean.R033.WindowDomination
import KiwiLean.P4b.BarrierLimit
/-! True stationarity of every translated sech persistence interval, by exact joint Gaussian laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem sech_grid_shift (L:PathLaw stationary) (a:ℝ) (s:Finset ℝ):
    gridProb (fun ω t=>L.X (a+t) ω) L.μ s=gridProb L.samples L.μ s:=by
  let t:↥s→ℝ:=fun i=>i
  let u:=fun i=>a+t i
  have ha:=L.grid t;have hb:=L.grid u
  have he (i j):stationary (u i) (u j)=stationary (t i) (t j):=by simp [u,stationary]
  unfold gridProb PathLaw.samples
  rw [orthant_law (gaussian_grid L.gaussian u).aemeasurable,orthant_law (gaussian_grid L.gaussian t).aemeasurable]
  exact le_antisymm (slepian_barrier hb ha (fun i=>he i i) (fun i j=>(he i j).le) 0)
    (slepian_barrier ha hb (fun i=>(he i i).symm) (fun i j=>(he i j).ge) 0)
theorem sech_shift (L:PathLaw stationary) (a:ℝ) {T:ℝ} (ht:0≤T):
    L.μ.real (below L.X (Icc a (a+T)) 0)=survival L.samples L.μ T:=by
  let := (Set.nonempty_Icc.mpr ht).to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  have hx:∀ᵐ ω ∂L.μ,Continuous (fun t=>L.X (a+t) ω):=ae_of_all _ (fun ω=>(L.cont ω).comp (continuous_const.add continuous_id))
  have he:=grid_tendsto (μ:=L.μ) (X:=fun ω t=>L.X (a+t) ω) (fun t=>L.meas (a+t)) hx hz
  simp_rw [sech_grid_shift] at he
  refine Eq.trans ?_ (tendsto_nhds_unique he (grid_tendsto (μ:=L.μ) (X:=L.samples) L.meas (ae_of_all _ L.cont) hz))
  unfold survival;apply congrArg L.μ.real;ext ω;constructor
  · intro hω t ht';exact hω (a+t) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  · intro hω t ht';simpa using hω (t-a) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
#print axioms sech_shift
end KiwiLean.R033

