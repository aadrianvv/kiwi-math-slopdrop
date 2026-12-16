import KiwiLean.R400.FixedSchifferInnerPatch
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual exterior Schiffer motion without an assumed analytic flow

For real t replace the exterior flow in §2 by the explicit analytic
map (z+t v(z))/(1+C t²). Boundary tangency removes the linear term
of the outer squared norm; choose C to leave a strict inward margin.
The inner circle stays inside by uniform boundedness, and maximum
modulus controls the whole punctured exterior. Thus composition
with f is legitimate without extending f past |z|=R. This does not
assert the final cutoff/Beltrami straightening.
-/

namespace KiwiLean.R400.FixedSchifferExterior

open Set Filter Metric Complex Bornology
open scoped Topology ComplexConjugate
open FixedSchifferInnerPatch FixedStationarityFields
noncomputable section

def closedExterior (R r : ℝ) (x : ℂ) : Set ℂ :=
  closedBall 0 R ∩ (ball x r)ᶜ

def exterior (R r : ℝ) (x : ℂ) : Set ℂ :=
  ball 0 R ∩ (closedBall x r)ᶜ

def adjustedMotion (C : ℝ) (v : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (z+(t:ℂ)*v z)/((1+C*t^2:ℝ):ℂ)

private theorem exterior_closure_subset (R r : ℝ) (x : ℂ) :
    closure (exterior R r x) ⊆ closedExterior R r x := by
  apply closure_minimal
  · exact inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall)
  · exact isClosed_closedBall.inter isOpen_ball.isClosed_compl

private theorem closedExterior_compact (R r : ℝ) (x : ℂ) :
    IsCompact (closedExterior R r x) :=
  (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_closedBall.inter isOpen_ball.isClosed_compl) inter_subset_left

private theorem exterior_frontier {R r : ℝ} {x : ℂ} (rp : 0<R) (sp : 0<r) :
    frontier (exterior R r x) ⊆ sphere 0 R ∪ sphere x r := by
  intro z hz
  rcases frontier_inter_subset (ball (0:ℂ) R) (closedBall x r)ᶜ hz with ho | hi
  · left
    exact (frontier_ball (0:ℂ) rp.ne') ▸ ho.1
  · right
    have e : frontier (closedBall x r)ᶜ = sphere x r := by
      rw [frontier_compl,frontier_closedBall _ sp.ne']
    exact e ▸ hi.2

/-- On the outer circle, the exact first-order tangent move has no
linear term in its squared norm. -/
theorem tangent_norm_square {R t : ℝ} {z u : ℂ} (rp : 0<R)
    (circle : ‖z‖=R) (tangent : (u/z).re=0) :
    ‖z+(t:ℂ)*u‖^2=R^2+t^2*‖u‖^2 := by
  have zNZ : z≠0 := norm_pos_iff.mp (by rw [circle]; exact rp)
  have conjZ : conj z=(R:ℂ)^2/z := by
    apply (eq_div_iff zNZ).2
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,circle,Complex.ofReal_pow]
  have prod : (conj z*u).re=0 := by
    rw [conjZ,div_mul_eq_mul_div,mul_div_assoc,← Complex.ofReal_pow,Complex.re_ofReal_mul,tangent,mul_zero]
  have prod' : (z*conj u).re=0 := by
    have e : z*conj u=conj (conj z*u) := by rw [map_mul,Complex.conj_conj]
    rw [e,Complex.conj_re,prod]
  have realCross : (z*conj ((t:ℂ)*u)).re=0 := by
    rw [map_mul,Complex.conj_ofReal,← mul_assoc,mul_comm z (t:ℂ),mul_assoc,Complex.re_ofReal_mul,prod',mul_zero]
  have e := RCLike.normSq_add z ((t:ℂ)*u)
  simp only [RCLike.normSq_to_complex,RCLike.re_to_complex] at e
  rw [← Complex.sq_norm,← Complex.sq_norm,← Complex.sq_norm,realCross,mul_zero,add_zero,
    circle,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at e
  exact e

theorem adjustedMotion_deriv (C : ℝ) (v : ℂ → ℂ) (z : ℂ) :
    HasDerivAt (fun t => adjustedMotion C v t z) (v z) 0 := by
  have idR : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp
  have num := (idR.mul_const (v z)).const_add z
  have den := (((hasDerivAt_pow 2 (0:ℝ)).const_mul C).const_add 1).ofReal_comp
  have dc : HasDerivAt (fun t : ℝ => ((1+C*t^2:ℝ):ℂ)) 0 0 := by simpa using den
  have h := num.div dc (by norm_num)
  change HasDerivAt (fun t : ℝ => adjustedMotion C v t z) _ 0 at h
  simpa using h

private theorem divisor_positive {C : ℝ} (nonneg : 0≤C) (t : ℝ) :
    0<1+C*t^2 := by positivity

theorem adjustedMotion_analytic {C t : ℝ} {v : ℂ → ℂ} {z : ℂ}
    (nonneg : 0≤C) (av : AnalyticAt ℂ v z) : AnalyticAt ℂ (adjustedMotion C v t) z := by
  unfold adjustedMotion
  exact (analyticAt_id.add (analyticAt_const.mul av)).div analyticAt_const
    (Complex.ofReal_ne_zero.2 (divisor_positive nonneg t).ne')

theorem adjustedMotion_norm_le {C t : ℝ} {v : ℂ → ℂ} {z : ℂ} (nonneg : 0≤C) :
    ‖adjustedMotion C v t z‖ ≤ ‖z‖+|t| *‖v z‖ := by
  unfold adjustedMotion
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (divisor_positive nonneg t)]
  calc
    _ ≤ ‖z+(t:ℂ)*v z‖ := div_le_self (norm_nonneg _) (by nlinarith [mul_nonneg nonneg (sq_nonneg t)])
    _ ≤ _ := by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_add_le z ((t:ℂ)*v z)

theorem adjustedMotion_uniform_error {C t R M : ℝ} {v : ℂ → ℂ} {z : ℂ}
    (nonneg : 0≤C) (small : |t|≤1) (hz : ‖z‖≤R) (hv : ‖v z‖≤M) :
    ‖adjustedMotion C v t z-z-(t:ℂ)*v z‖ ≤ C*t^2*(R+M) := by
  have pos := divisor_positive nonneg t
  have nz := Complex.ofReal_ne_zero.2 pos.ne'
  have identity : adjustedMotion C v t z-z-(t:ℂ)*v z =
      -((C*t^2:ℝ):ℂ)*adjustedMotion C v t z := by
    unfold adjustedMotion
    field_simp [nz]
    push_cast
    ring
  rw [identity,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg nonneg (sq_nonneg t))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg nonneg (sq_nonneg t))
  calc
    _ ≤ ‖z‖+|t| *‖v z‖ := adjustedMotion_norm_le nonneg
    _ ≤ R+M := add_le_add hz ((mul_le_of_le_one_left (norm_nonneg _) small).trans hv)

/-- Actual bounded disk readout for the damped exterior motion around
one pole, sufficient for each source rational test field. -/
theorem exists_adjusted_exterior_motion {R r : ℝ} {x : ℂ} {v : ℂ → ℂ}
    (rp : 0<R) (sp : 0<r) (gap : ‖x‖+r<R)
    (analytic : AnalyticOnNhd ℂ v (closedExterior R r x))
    (tangent : ∀ z : ℂ, ‖z‖=R → (v z/z).re=0) :
    ∃ C ε : ℝ, 0<C ∧ 0<ε ∧ ∀ t : ℝ, |t|<ε →
      MapsTo (adjustedMotion C v t) (exterior R r x) (ball (0:ℂ) R) := by
  have imageBound : Bornology.IsBounded (v '' closedExterior R r x) :=
    ((closedExterior_compact R r x).image_of_continuousOn analytic.continuousOn).isBounded
  obtain ⟨M,hm⟩ := imageBound.exists_norm_le
  let N := max M 1
  have np : 0<N := zero_lt_one.trans_le (le_max_right _ _)
  have bound {z : ℂ} (hz : z∈closedExterior R r x) : ‖v z‖≤N :=
    (hm (v z) ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  let C := (N^2+1)/R^2
  have cp : 0<C := by dsimp [C]; positivity
  have cEq : R^2*C=N^2+1 := by dsimp [C]; field_simp [rp.ne']
  let ε := (R-(‖x‖+r))/(2*N)
  have ep : 0<ε := div_pos (sub_pos.mpr gap) (mul_pos (by norm_num) np)
  refine ⟨C,ε,cp,ep,?_⟩
  intro t ht z hz
  by_cases ht0 : t=0
  · subst t
    exact (by simpa [adjustedMotion] using hz.1)
  have tPos : 0<t^2 := sq_pos_of_ne_zero ht0
  have θ : 0<1+C*t^2 := divisor_positive cp.le t
  let outerCap : ℝ := Real.sqrt (R^2+t^2*N^2)/(1+C*t^2)
  let innerCap : ℝ := (‖x‖+r+R)/2
  have oStrict : outerCap<R := by
    change Real.sqrt (R^2+t^2*N^2)/(1+C*t^2)<R
    apply (div_lt_iff₀ θ).2
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_pos rp θ).le).1
    rw [Real.sq_sqrt (by positivity : 0≤R^2+t^2*N^2)]
    have m := congrArg (fun y : ℝ => y*t^2) cEq
    nlinarith [mul_nonneg (sq_nonneg (R*C)) (sq_nonneg (t^2)),
      mul_pos (sq_pos_of_ne_zero np.ne') tPos]
  have iStrict : innerCap<R := by dsimp [innerCap]; linarith
  have front (w : ℂ) (hw : w∈frontier (exterior R r x)) :
      ‖adjustedMotion C v t w‖≤max outerCap innerCap := by
    have vBound := bound (exterior_closure_subset R r x (frontier_subset_closure hw))
    rcases exterior_frontier rp sp hw with outer | inner
    · have circle : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using outer
      have sq := pow_le_pow_left₀ (norm_nonneg _) vBound 2
      have sqNorm := tangent_norm_square (t:=t) rp circle (tangent w circle)
      apply le_trans _ (le_max_left _ _)
      unfold adjustedMotion outerCap
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos θ]
      apply (div_le_div_iff_of_pos_right θ).2
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rw [sqNorm,Real.sq_sqrt (by positivity : 0≤R^2+t^2*N^2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sq tPos.le)
    · have dist : ‖w-x‖=r := by simpa only [mem_sphere,dist_eq_norm] using inner
      have nw : ‖w‖≤‖x‖+r := by
        have tri := norm_add_le x (w-x)
        rwa [show x+(w-x)=w by ring, dist] at tri
      have tBound : |t| *N<(R-(‖x‖+r))/2 := by
        have e := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) np)).1 ht
        linarith
      apply le_trans _ (le_max_right _ _)
      apply (adjustedMotion_norm_le cp.le).trans
      have m := mul_le_mul_of_nonneg_left vBound (abs_nonneg t)
      dsimp [innerCap]
      linarith
  have dClosure : DifferentiableOn ℂ (adjustedMotion C v t) (closure (exterior R r x)) :=
    fun w hw => (adjustedMotion_analytic cp.le
      (analytic w (exterior_closure_subset R r x hw))).differentiableAt.differentiableWithinAt
  have diff : DiffContOnCl ℂ (adjustedMotion C v t) (exterior R r x) := dClosure.diffContOnCl
  have supBound := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset inter_subset_left) diff front (subset_closure hz)
  rw [mem_ball,dist_zero_right]
  exact supBound.trans_lt (max_lt oStrict iStrict)

/-- The exact exterior holomorphic composition with f, from its
actual domain alone. The pole disk is away from the outer boundary. -/
theorem exists_exterior_schiffer_composition {R r : ℝ} {x : ℂ} {v f : ℂ → ℂ}
    (rp : 0<R) (sp : 0<r) (gap : ‖x‖+r<R)
    (av : AnalyticOnNhd ℂ v (closedExterior R r x))
    (tangent : ∀ z : ℂ, ‖z‖=R → (v z/z).re=0)
    (af : AnalyticOnNhd ℂ f (ball (0:ℂ) R)) :
    ∃ C ε : ℝ, 0<C ∧ 0<ε ∧ ∀ t : ℝ, |t|<ε →
      AnalyticOnNhd ℂ (fun z => f (adjustedMotion C v t z)) (exterior R r x) := by
  obtain ⟨C,ε,cp,ep,maps⟩ := exists_adjusted_exterior_motion rp sp gap av tangent
  refine ⟨C,ε,cp,ep,?_⟩
  intro t ht z hz
  exact (af _ (maps t ht hz)).comp
    (adjustedMotion_analytic cp.le (av z (exterior_closure_subset R r x (subset_closure hz))))

theorem schifferField_analytic_closedExterior {R r : ℝ} {x : ℂ}
    (rp : 0<R) (rpos : 0<r) (xIn : ‖x‖<R) (n : ℕ) (coeff : ℂ) :
    AnalyticOnNhd ℂ (schifferField R n coeff x) (closedExterior R r x) := by
  intro z hz
  have zbound : ‖z‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  have different : z≠x := by
    intro e
    exact hz.2 (e ▸ mem_ball_self rpos)
  have dReflect : (R:ℂ)^2-conj x*z ≠ 0 := by
    have normLess : ‖conj x*z‖<R^2 := by
      rw [norm_mul,Complex.norm_conj,pow_two]
      calc
        _ ≤ ‖x‖*R := mul_le_mul_of_nonneg_left zbound (norm_nonneg _)
        _ < _ := mul_lt_mul_of_pos_right xIn rp
    intro e
    have no := congrArg norm (sub_eq_zero.mp e)
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at no
    exact normLess.ne' no
  have p : AnalyticAt ℂ (fun u : ℂ => coeff/(u-x)^n) z :=
    analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow n)
      (pow_ne_zero _ (sub_ne_zero.mpr different))
  have q : AnalyticAt ℂ (reflectedTerm R n coeff x) z := by
    unfold reflectedTerm
    exact (analyticAt_const.mul (analyticAt_id.pow _)).div
      (analyticAt_const.mul ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow _))
      (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 rp.ne')) (pow_ne_zero _ dReflect))
  exact p.sub q

/-- The actual original simple and double fields give legitimate
holomorphic exterior compositions at small real time. -/
theorem exists_actual_pole_exterior {R r : ℝ} {x : ℂ} {f : ℂ → ℂ}
    (rp : 0<R) (rpos : 0<r) (gap : ‖x‖+r<R)
    (af : AnalyticOnNhd ℂ f (ball (0:ℂ) R)) (coeff : ℂ)
    {n : ℕ} (poleOrder : n=1 ∨ n=2) :
    ∃ C ε : ℝ, 0<C ∧ 0<ε ∧ ∀ t : ℝ, |t|<ε →
      MapsTo (adjustedMotion C (schifferField R n coeff x) t) (exterior R r x)
        (ball (0:ℂ) R) ∧
      AnalyticOnNhd ℂ (fun z => f (adjustedMotion C (schifferField R n coeff x) t z))
        (exterior R r x) := by
  have xIn : ‖x‖<R := by linarith
  have av := schifferField_analytic_closedExterior rp rpos xIn n coeff
  have tang (z : ℂ) (hc : ‖z‖=R) : (schifferField R n coeff x z/z).re=0 := by
    rcases poleOrder with rfl | rfl
    · rw [schifferField_one]
      exact poleField_tangent rp hc xIn
    · rw [schifferField_two]
      exact doublePoleField_tangent rp hc xIn
  obtain ⟨C,ε,cp,ep,map⟩ := exists_adjusted_exterior_motion rp rpos gap av tang
  refine ⟨C,ε,cp,ep,fun t ht => ⟨map t ht,?_⟩⟩
  intro z hz
  exact (af _ (map t ht hz)).comp
    (adjustedMotion_analytic cp.le (av z (exterior_closure_subset R r x (subset_closure hz))))

end
end KiwiLean.R400.FixedSchifferExterior
