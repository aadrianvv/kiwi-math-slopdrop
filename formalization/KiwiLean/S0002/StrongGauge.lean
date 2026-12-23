import KiwiLean.S0002.EuclideanPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Compactness.Compact

/-! Compactness gives a *uniform* positive lower bound for the actual
line Hessian of the squared perturbed Minkowski gauge. The zero-parameter
quadratic and its line derivatives are computed, not assumed in the input. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter Metric NormedSpace
open scoped Topology InnerProductSpace ContDiff

abbrev GaugeParameters := ℝ×(E×E)
private abbrev X := ℝ×GaugeParameters
def energyAt (ε : ℝ) (x : E) := ‖x‖^2/2*Real.exp (-2*ε*fEuclidean (normalize x))
private def linePoint (u v : E) (t : ℝ) := u+t • v
private def jointEnergy (x : X) := energyAt x.2.1 (linePoint x.2.2.1 x.2.2.2 x.1)
private def partial (F : X→ℝ) (x : X) := fderiv ℝ F x ((1:ℝ),(0:GaugeParameters))
def hess (p : GaugeParameters) := partial (partial jointEnergy) (0,p)

private theorem partial_regular (F : X→ℝ) {x : X} {k : ℕ} (h : ContDiffAt ℝ (k+1) F x) :
    ContDiffAt ℝ k (partial F) x :=
  (h.fderiv_right (m:=k) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

private theorem joint_regular {x : X} (hx : linePoint x.2.2.1 x.2.2.2 x.1≠0) :
    ContDiffAt ℝ 2 jointEnergy x := by
  let L (w : X) := linePoint w.2.2.1 w.2.2.2 w.1
  have P : ContDiffAt ℝ 2 L x := by unfold L linePoint;fun_prop
  have N : ContDiffAt ℝ 2 (fun w : X ↦ normalize (L w)) x :=
    ((P.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul P
  change ContDiffAt ℝ 2 (fun w : X ↦ ‖L w‖^2/2*Real.exp (-2*w.2.1*fEuclidean (normalize (L w)))) x
  exact ((P.norm_sq ℝ).div_const 2).mul (((contDiffAt_const.mul (contDiffAt_fst.comp x contDiffAt_snd)).mul
    ((fEuclidean_smooth 2).contDiffAt.comp x N)).exp

private theorem physical_hessian_cont {p : GaugeParameters} (hp : p.2.1≠0) : ContinuousAt hess p := by
  have j := joint_regular (x:=(0,p)) (by simpa [linePoint] using hp)
  have a : ContDiffAt ℝ 1 (partial jointEnergy) (0,p) := partial_regular _ j
  have b : ContDiffAt ℝ 0 (partial (partial jointEnergy)) (0,p) := partial_regular _ a
  exact b.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

private theorem partial_eq_deriv (F : X→ℝ) (t : ℝ) (p : GaugeParameters)
    (df : DifferentiableAt ℝ F (t,p)) :
    partial F (t,p) = deriv (fun s : ℝ ↦ F (s,p)) t :=
  ((df.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).deriv).symm

/-- Literal second derivative in the physical line direction. -/
theorem hess_actual (ε : ℝ) (u v : E) (hu : u≠0) : hess (ε,u,v) =
    deriv (deriv (fun t ↦ energyAt ε (linePoint u v t))) 0 := by
  let p : GaugeParameters := (ε,u,v)
  have j := joint_regular (x:=(0,p)) (by simpa [p,linePoint] using hu)
  have a : ContDiffAt ℝ 1 (partial jointEnergy) (0,p) := partial_regular _ j
  have near : ∀ᶠ t : ℝ in 𝓝 0, linePoint u v t≠0 :=
    (show Continuous (linePoint u v) by unfold linePoint;fun_prop).continuousAt.eventually_ne
      (by simpa [linePoint] using hu)
  have E' : (fun t : ℝ ↦ partial jointEnergy (t,p)) =ᶠ[𝓝 0] deriv (fun t ↦ energyAt ε (linePoint u v t)) := by
    filter_upwards [near] with t ht
    exact partial_eq_deriv jointEnergy t p ((joint_regular ht).differentiableAt (by decide))
  exact (partial_eq_deriv _ 0 p (a.differentiableAt (by decide))).trans E'.deriv_eq

private theorem zero_hessian (u v : E) (hu : u≠0) : hess (0,u,v)=‖v‖^2 := by
  rw [hess_actual _ _ _ hu]
  have F : (fun t ↦ energyAt 0 (linePoint u v t))=fun t : ℝ ↦
      ‖u‖^2/2+t*⟪u,v⟫_ℝ+(t^2/2)*‖v‖^2 := by
    funext t
    simp [energyAt,linePoint,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [F]
  have D : deriv (fun t : ℝ ↦ ‖u‖^2/2+t*⟪u,v⟫_ℝ+(t^2/2)*‖v‖^2)=
      (fun t : ℝ ↦ ⟪u,v⟫_ℝ+t*‖v‖^2) := by
    funext t
    have H := (((hasDerivAt_id t).mul_const (⟪u,v⟫_ℝ)).const_add (‖u‖^2/2)).add
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (‖v‖^2))
    rw [H.deriv];dsimp;ring
  rw [D,((hasDerivAt_id (0:ℝ)).mul_const (‖v‖^2) |>.const_add (⟪u,v⟫_ℝ)).deriv,one_mul]

/-- Every oriented unit basepoint and every oriented Euclidean unit tangent
(in fact every unit ambient vector) shares the same ε-neighborhood. -/
theorem energy_uniform_strong : ∀ᶠ ε : ℝ in 𝓝 0,∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t ↦ energyAt ε (linePoint u v t))) 0 := by
  let B := sphere (0:E) 1
  let K := B ×ˢ B
  let U := interior {p : GaugeParameters | (1/2:ℝ)<hess p}
  have compact : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have incl : ({0}:Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨ε,u,v⟩ ⟨h0,hu,hv⟩
    have eu : ‖u‖=1 := by simpa [B,mem_sphere,dist_zero_right] using hu
    have ev : ‖v‖=1 := by simpa [B,mem_sphere,dist_zero_right] using hv
    have nz : u≠0 := by intro H;simpa [H] using eu
    obtain rfl : ε=0 := h0
    apply mem_interior_iff_mem_nhds.mpr
    apply (physical_hessian_cont (p:=(0,u,v)) nz).eventually_gt
    rw [zero_hessian u v nz,ev];norm_num
  obtain ⟨I,J,oI,_,i0,jK,inside⟩ := generalized_tube_lemma isCompact_singleton compact isOpen_interior incl
  filter_upwards [oI.mem_nhds (i0 (mem_singleton _))] with ε hε
  intro u hu v hv
  have nz : u≠0 := by intro h;simpa [h] using hu
  rw [←hess_actual _ _ _ nz]
  have uv : (u,v)∈K := ⟨by simpa [B,mem_sphere,dist_zero_right] using hu,
      by simpa [B,mem_sphere,dist_zero_right] using hv⟩
  exact interior_subset (inside ⟨hε,jK uv⟩)

#print axioms hess_actual
#print axioms energy_uniform_strong
end
end KiwiLean.S0002.PhysicalFourier
