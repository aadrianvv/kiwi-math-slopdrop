import KiwiLean.S0002.UniformSpeedJet
import KiwiLean.S0002.AmbientTaylor

/-! Uniform Taylor estimate around any reference unit tangent pair for
the true constant-round-speed pullback. Relative velocities may be large
on small sets: the first variation has a globally quadratic error on
the entire radius-two ball, not merely a local C¹ estimate. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Metric NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def physSecond (F : E→ℝ) (p : E×E) : ℝ := twiceSecond F p.1 p.2 ((fderiv ℝ F p.1) p.2)/2

omit [FiniteDimensional ℝ E] in
private theorem second_smooth (F : E→ℝ) (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (physSecond F) := by
  have C : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have D := (C.comp (contDiff_fst (F:=E))).clm_apply (contDiff_snd (F:=E))
  have V := (C.comp (contDiff_snd (E:=E))).clm_apply (contDiff_fst (E:=E))
  unfold physSecond twiceSecond
  exact (((((hF.of_succ.comp contDiff_fst).sub (hF.of_succ.comp contDiff_snd)).pow 2).add (D.pow 2)).sub
    ((contDiff_const.mul D).mul V)).div_const 2

/-- Sharp form of the first-order linearization needed for the L¹
remainder: energy errors, not sup norms of angular velocities. -/
theorem first_jet_error (F : E→ℝ) (hF : ContDiff ℝ 2 F) :
    ∃ B : ℝ,0≤B ∧ ∀u v e g : E, ‖u‖=1 → 1/2≤‖v‖ → ‖v‖≤2 → ‖e‖=1 → ‖g‖=1 →
    |‖v‖*(F u-F (NormedSpace.normalize v))-
       (F e-F g+fderiv ℝ F e (u-e)-fderiv ℝ F g (v-g))| ≤
       B*(|‖v‖-1|+‖u-e‖^2+‖v-g‖^2) := by
  obtain ⟨K,k0,kb⟩ := normalize_constant_speed_error F hF.of_succ
  obtain ⟨L,l0,lb⟩ := ambient_taylor_on_ball F hF 2
  refine ⟨K+L,add_nonneg k0 l0,?_⟩
  intro u v e g hu hv h2 he hg
  have ins (x : E) (x1 : ‖x‖=1) : x∈closedBall (0:E) 2 := by simp [mem_closedBall,dist_zero_right,x1]
  have vi : v∈closedBall (0:E) 2 := by simpa [mem_closedBall,dist_zero_right] using h2
  have U := lb e (ins e he) u (ins u hu)
  have V := lb g (ins g hg) v vi
  let A := ‖v‖*(F u-F (NormedSpace.normalize v))-(F u-F v)
  let C := F u-F e-fderiv ℝ F e (u-e)
  let D := F v-F g-fderiv ℝ F g (v-g)
  have kb' : |A|≤K*|‖v‖-1| := kb u hu v hv h2
  have eq : ‖v‖*(F u-F (NormedSpace.normalize v))-
       (F e-F g+fderiv ℝ F e (u-e)-fderiv ℝ F g (v-g))=(A+C)-D := by dsimp [A,C,D];ring
  rw [eq]
  have ACD := abs_sub (A+C) D
  have AC := abs_add_le A C
  have uc : |C|≤L*‖u-e‖^2 := U
  have vd : |D|≤L*‖v-g‖^2 := V
  nlinarith only [ACD,AC,kb',uc,vd,mul_nonneg l0 (abs_nonneg (‖v‖-1)),
    mul_nonneg k0 (sq_nonneg ‖u-e‖),mul_nonneg k0 (sq_nonneg ‖v-g‖)]

/-- The second coefficient is a globally C¹ function of the two ambient
variables, and its difference has linear growth in the H¹ displacement. -/
theorem second_jet_error (F : E→ℝ) (hF : ContDiff ℝ 2 F) :
    ∃ B : ℝ,0≤B ∧ ∀u v e g : E, ‖u‖=1 → 1/2≤‖v‖ → ‖e‖=1 → ‖g‖=1 →
    |‖v‖*physSecond F (u,NormedSpace.normalize v)-physSecond F (e,g)|≤
       B*(|‖v‖-1|+‖u-e‖+‖v-g‖) := by
  let J := physSecond F
  have sj := second_smooth F hF
  let K := closedBall (0:E×E) 1
  obtain ⟨L,hL⟩ := sj.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0:E×E) 1) (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E×E) 1).exists_bound_of_continuousOn sj.continuous.continuousOn
  refine ⟨|M|+L,by positivity,?_⟩
  intro u v e g hu hv he hg
  have nz : v≠0 := norm_ne_zero_iff.mp (by linarith : ‖v‖≠0)
  let z := NormedSpace.normalize v
  have z1 : ‖z‖=1 := norm_normalize nz
  have ins (x y : E) (hx : ‖x‖=1) (hy : ‖y‖=1) : (x,y)∈K := by simp [K,mem_closedBall,dist_zero_right,Prod.norm_def,hx,hy]
  have U := ins u z hu z1
  have G := ins e g he hg
  have M0 : |J (u,z)|≤|M| := (hM (u,z) U).trans (le_abs_self _)
  have LP := hL.dist_le_mul (u,z) U (e,g) G
  have zdist : dist z v=|‖v‖-1| := by
    have H : z-v=(1-‖v‖)•z := by rw [sub_smul,one_smul,norm_smul_normalize]
    rw [dist_eq_norm,H,norm_smul,Real.norm_eq_abs,z1,mul_one,abs_sub_comm]
  have D : dist (u,z) (e,g)≤‖u-e‖+|‖v‖-1|+‖v-g‖ := by
    rw [Prod.dist_eq];apply max_le
    · rw [dist_eq_norm];linarith [abs_nonneg (‖v‖-1),norm_nonneg (v-g)]
    · have h := dist_triangle z v g;rw [zdist,dist_eq_norm v g] at h;linarith [norm_nonneg (u-e)]
  change |‖v‖*J (u,z)-J (e,g)|≤_
  rw [show ‖v‖*J (u,z)-J (e,g)=(‖v‖-1)*J (u,z)+(J (u,z)-J (e,g)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have M' := mul_le_mul_of_nonneg_left M0 (abs_nonneg (‖v‖-1))
  have F' : |J (u,z)-J (e,g)|≤(L:ℝ)*(‖u-e‖+|‖v‖-1|+‖v-g‖) := by
    apply (show |J (u,z)-J (e,g)|≤(L:ℝ)*dist (u,z) (e,g) from LP).trans
    exact mul_le_mul_of_nonneg_left D L.coe_nonneg
  nlinarith only [M',F',mul_nonneg (abs_nonneg M) (norm_nonneg (u-e)),
      mul_nonneg (abs_nonneg M) (norm_nonneg (v-g))]

#print axioms first_jet_error
#print axioms second_jet_error
end
end KiwiLean.S0002.Pullback
