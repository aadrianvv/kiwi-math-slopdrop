import KiwiLean.R404.WindowAllDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! An identified pointwise zeroth-order grid limit is smooth in its
open volume variable from only local all-order bounds, not assumed
convergence of any derivative profile. -/
noncomputable section
namespace KiwiLean.R404
open Set Filter Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff

theorem smooth_grid_value {a b:ℝ}(hab:a<b)(ha:0≤a)(M C:ℕ→ℝ)(q:ℕ→ℕ→ℝ)
    (pos:∀i,0<M i)(grow:Tendsto M atTop atTop)(bounds:WindowNodalBounds a b M C q)
    (f:ℝ→ℝ)(value:∀x∈Ioo a b,Tendsto (fun i=>scaled (M i) (C i) 0 (q i) ⌊M i*x⌋₊) atTop (𝓝 (f x))):
    ContDiffOn ℝ ∞ f (Ioo a b):=by
  obtain ⟨J,u,ug,lim,der⟩:=window_profiles_derivative_subseq hab ha M C q pos grow bounds
  have B:WindowNodalBounds a b (M ∘ u) (C ∘ u) (q ∘ u):=by
    intro j
    obtain ⟨A,nn,H⟩:=bounds j
    exact ⟨A,nn,fun i=>H (u i)⟩
  have flo:=floor_uniform_of_interpolation_uniform ha (M ∘ u) (C ∘ u) (q ∘ u) (fun i=>pos _) (grow.comp ug.tendsto_atTop) B 0 (J 0) (lim 0)
  let F:=fun j:ℕ=>fun x:ℝ=>J j (projIcc a b hab.le x)
  have val:EqOn f (F 0) (Ioo a b):=by
    intro x h
    have hh:Icc a b:=⟨x,Ioo_subset_Icc_self h⟩
    have e:projIcc a b hab.le x=hh:=projIcc_of_mem hab.le hh.property
    change f x=J 0 (projIcc a b hab.le x);rw [e]
    exact tendsto_nhds_unique ((value x h).comp ug.tendsto_atTop) (flo.tendsto_at hh)
  have deriv (j:ℕ){x:ℝ}(hx:x∈Ioo a b):HasDerivAt (F j) (F (j+1) x) x:=der j x hx
  have iter (j:ℕ):EqOn (iteratedDeriv j (F 0)) (F j) (Ioo a b):=by
    induction j with
    | zero=>intro x _;simp only [iteratedDeriv_zero]
    | succ j ih=>
      intro x hx;rw [iteratedDeriv_succ]
      have eq:iteratedDeriv j (F 0)=ᶠ[𝓝 x] F j:=(isOpen_Ioo.eventually_mem hx).mono (fun _ hy=>ih hy)
      exact eq.deriv_eq.trans (deriv j hx).deriv
  have sm:ContDiffOn ℝ ∞ (F 0) (Ioo a b):=by
    apply contDiffOn_of_differentiableOn_deriv
    intro m _
    have d:DifferentiableOn ℝ (F m) (Ioo a b):=fun _ h=>(deriv m h).differentiableAt.differentiableWithinAt
    exact d.congr ((iteratedDerivWithin_of_isOpen isOpen_Ioo).trans (iter m))
  exact sm.congr val

#print axioms smooth_grid_value
end KiwiLean.R404
end
