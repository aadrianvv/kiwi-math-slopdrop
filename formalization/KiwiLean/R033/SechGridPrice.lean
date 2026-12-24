import KiwiLean.R033.SechColumn
import KiwiLean.R033.WindowDomination
import KiwiLean.R033.WindowFloor
/-! An actual strictly positive uniform price for a negative unit-interval
test at *any* position, including the ends of the truncated noise window.
It uses only concrete path continuity, a covariance-column shift and
finite-dimensional Slepian; no persistence comparison or local price is
included as a hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem sech_unit_column {v w:ℝ} (hv:v∈Icc (0:ℝ) 1) (hw:w∈Icc (0:ℝ) 1):
    (exp 1)⁻¹≤stationary v w:=by
  change (exp 1)⁻¹≤(cosh ((v-w)/2))⁻¹
  apply inv_anti₀ (cosh_pos _)
  rw [Real.cosh_eq]
  have e:=exp_le_exp.mpr (show (v-w)/2≤1 by linarith only [hv.2,hw.1])
  have e':=exp_le_exp.mpr (show -((v-w)/2)≤1 by linarith only [hv.1,hw.2])
  linarith
theorem negative_grid_mass (L:PathLaw stationary) (C:ℝ) (hC:0≤C):∃p:ℝ,0 < p ∧
    ∀ {ι:Type} [Fintype ι] [Nonempty ι] (u:ℝ) (t:ι→ℝ), (∀i,t i∈Icc u (u+1)) →
    p≤Orthant (fun ω i=>L.X (t i) ω) L.μ (fun _=>-C):=by
  obtain ⟨k,hk⟩:=sech_high_barrier L 1
  let M:ℝ:=k;let a:ℝ:=(exp 1)⁻¹
  let H:=L.μ.real (below L.X (Icc 0 1) (fun _=>M))
  let V:=exp (((M+C)/a)^2)
  have va:0 < V:=exp_pos _
  have ha:0 < a:=inv_pos.mpr (exp_pos _)
  refine ⟨H^2/V,div_pos (pow_pos hk 2) va,?_⟩
  intro ι _ _ u t loc
  let t':=fun i=>t i-u
  have iv(i):t' i∈Icc (0:ℝ) 1:=⟨by dsimp [t'];linarith only [(loc i).1],by dsimp [t'];linarith only [(loc i).2]⟩
  let j:ι:=Classical.arbitrary ι
  have mh:H≤Orthant (fun ω i=>L.X (t' i) ω) L.μ (fun _=>M):=
    measureReal_mono (fun _ hw i=>hw _ (iv i))
  have J:=orthant_column_cost (L.grid t') j (by simp [stationary]) ha (Nat.cast_nonneg k) hC (fun i=>sech_unit_column (iv i) (iv j))
  rw [←orthant_law (gaussian_grid L.gaussian t').aemeasurable] at J
  have S:∀i l,stationary (t' i) (t' l)=stationary (t i) (t l):=by intro i l;simp [stationary,t']
  have cmp:=slepian_barrier (L.grid t') (L.grid t) (fun i=>S i i) (fun i l=>(S i l).le) (fun _=>-C)
  rw [←orthant_law (gaussian_grid L.gaussian t').aemeasurable,←orthant_law (gaussian_grid L.gaussian t).aemeasurable] at cmp
  refine ((div_le_iff₀ va).2 ?_).trans cmp
  rw [mul_comm]
  exact (pow_le_pow_left₀ hk.le mh 2).trans J
theorem finite_white_negative_unit (L:PathLaw stationary):
    ∃p:ℝ,0 < p ∧ ∀ {a b:ℝ},0 < a →2*a≤b→∀(Q:PathLaw (windowKernel a b))
    {ι:Type} [Fintype ι] [Nonempty ι] (u:ℝ) (t:ι→ℝ), (∀i,t i∈Icc u (u+1))→
    (∀i,a≤exp (t i) ∧ exp (t i)≤b)→p≤Orthant (fun ω i=>Q.X (t i) ω) Q.μ (fun _=>-(1:ℝ)):=by
  obtain ⟨p,hp,H⟩:=negative_grid_mass L (windowFloor⁻¹) (inv_nonneg.mpr windowFloor_pos.le)
  refine ⟨p,hp,?_⟩
  intro a b ha hab Q ι _ _ u t un band
  have ab:a < b:=by linarith only [ha,hab]
  let σ:=windowScale a b
  let X:=fun ω i=>σ (t i)*L.X (t i) ω
  let Y:=fun ω i=>Q.X (t i) ω
  have mX:AEMeasurable X L.μ:=Measurable.aemeasurable (Measurable.of_eval fun i=>(L.meas _).const_mul _)
  have mY:AEMeasurable Y Q.μ:=(gaussian_grid Q.gaussian t).aemeasurable
  have cmp:=slepian_barrier (L.scaled σ t) (Q.grid t)
    (fun i=>by rw [window_diag _ ab];simp [σ,stationary,sq]) (fun i j=>window_comparison _ _ ab) (fun _=>-(1:ℝ))
  rw [←orthant_law mX,←orthant_law mY] at cmp
  refine (H u t un).trans ((measureReal_mono ?_).trans cmp)
  intro ω h i
  have hi:=h i
  have fl:=windowScale_uniform ha hab (band i).1 (band i).2
  change σ (t i)*L.X (t i) ω≤ -1
  have e:=mul_le_mul_of_nonneg_left hi (scale_pos (t i) ab).le
  change σ (t i) * L.X (t i) ω ≤ σ (t i) * (-windowFloor⁻¹) at e
  change windowFloor ≤ σ (t i) at fl
  have bnd:=mul_le_mul_of_nonneg_right fl (inv_nonneg.mpr windowFloor_pos.le)
  rw [mul_inv_cancel₀ windowFloor_pos.ne'] at bnd
  change σ (t i)*L.X (t i) ω≤σ (t i)*(-windowFloor⁻¹) at e
  nlinarith only [e,bnd]
#print axioms negative_grid_mass
#print axioms finite_white_negative_unit
end KiwiLean.R033
