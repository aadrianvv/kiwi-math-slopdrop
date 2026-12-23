import KiwiLean.S0002.EuclideanPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Compactness.Compact

/-! A single perturbation radius works simultaneously for the entire compact
interpolation, all unit basepoints, and all unit ambient directions. At ε=0
the actual squared gauge is the Euclidean quadratic independently of s. -/
namespace KiwiLean.S0002.FamilyHessian
open KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter Metric NormedSpace
open scoped Topology InnerProductSpace ContDiff

abbrev GaugeParameters := ℝ×(ℝ×(E×E))
private abbrev X := ℝ×GaugeParameters
def energyAt (G : ℝ×E→ℝ) (ε s : ℝ) (x : E) := ‖x‖^2/2*Real.exp (-2*ε*G (s,NormedSpace.normalize x))
def linePoint (u v : E) (t : ℝ) := u+t • v
private def jointEnergy (G : ℝ×E→ℝ) (x : X) := energyAt G x.2.1 x.2.2.1 (linePoint x.2.2.2.1 x.2.2.2.2 x.1)
private def partialLine (F : X→ℝ) (x : X) := fderiv ℝ F x ((1:ℝ),(0:GaugeParameters))
def hess (G : ℝ×E→ℝ) (p : GaugeParameters) := partialLine (partialLine (jointEnergy G)) (0,p)

private theorem partial_regular (F : X→ℝ) {x : X} {k : ℕ} (h : ContDiffAt ℝ (k+1) F x) :
    ContDiffAt ℝ k (partialLine F) x :=
  (h.fderiv_right (m:=k) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

variable (G : ℝ×E→ℝ) (hG : ContDiff ℝ 2 G)

include hG in
private theorem joint_regular {x : X} (hx : linePoint x.2.2.2.1 x.2.2.2.2 x.1≠0) :
    ContDiffAt ℝ 2 (jointEnergy G) x := by
  let L (w : X) := linePoint w.2.2.2.1 w.2.2.2.2 w.1
  have P : ContDiffAt ℝ 2 L x := by unfold L linePoint;fun_prop
  have N : ContDiffAt ℝ 2 (fun w : X ↦ NormedSpace.normalize (L w)) x :=
    ((P.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul P
  change ContDiffAt ℝ 2 (fun w : X ↦ ‖L w‖^2/2*Real.exp (-2*w.2.1*G (w.2.2.1,NormedSpace.normalize (L w)))) x
  have S : ContDiffAt ℝ 2 (fun w : X ↦ w.2.2.1) x := by fun_prop
  exact ((P.norm_sq ℝ).div_const 2).mul (((contDiffAt_const.mul (contDiffAt_fst.comp x contDiffAt_snd)).mul
    (hG.contDiffAt.comp x (S.prodMk N))).exp)

include hG in
theorem physical_hessian_cont {p : GaugeParameters} (hp : p.2.2.1≠0) : ContinuousAt (hess G) p := by
  have j := joint_regular G hG (x:=(0,p)) (by simpa [linePoint] using hp)
  have a : ContDiffAt ℝ 1 (partialLine (jointEnergy G)) (0,p) := partial_regular _ j
  have b : ContDiffAt ℝ 0 (partialLine (partialLine (jointEnergy G))) (0,p) := partial_regular _ a
  exact b.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

private theorem partial_eq_deriv (F : X→ℝ) (t : ℝ) (p : GaugeParameters)
    (df : DifferentiableAt ℝ F (t,p)) :
    partialLine F (t,p) = deriv (fun s : ℝ ↦ F (s,p)) t :=
  ((df.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).deriv).symm

include hG in
/-- Literal second derivative in the physical line direction. -/
theorem hess_actual (ε s : ℝ) (u v : E) (hu : u≠0) : hess G (ε,s,u,v) =
    deriv (deriv (fun t : ℝ ↦ energyAt G ε s (linePoint u v t))) 0 := by
  let p : GaugeParameters := (ε,s,u,v)
  have j := joint_regular G hG (x:=(0,p)) (by simpa [p,linePoint] using hu)
  have a : ContDiffAt ℝ 1 (partialLine (jointEnergy G)) (0,p) := partial_regular _ j
  have near : ∀ᶠ t : ℝ in 𝓝 0, linePoint u v t≠0 :=
    (show Continuous (linePoint u v) by unfold linePoint;fun_prop).continuousAt.eventually_ne
      (by simpa [linePoint] using hu)
  have E' : (fun t : ℝ ↦ partialLine (jointEnergy G) (t,p)) =ᶠ[𝓝 0] deriv (fun t : ℝ ↦ energyAt G ε s (linePoint u v t)) := by
    filter_upwards [near] with t ht
    exact partial_eq_deriv (jointEnergy G) t p ((joint_regular G hG ht).differentiableAt (by decide))
  exact (partial_eq_deriv _ 0 p (a.differentiableAt (by decide))).trans E'.deriv_eq

#print axioms physical_hessian_cont
#print axioms hess_actual
end
end KiwiLean.S0002.FamilyHessian
