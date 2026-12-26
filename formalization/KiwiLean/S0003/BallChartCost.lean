import KiwiLean.S0003.BallSoftFarIntegral
import KiwiLean.S0003.BallTwoCap
/-! Genuine finite-chart two-target lower bound. No boundary values or
compact extension are needed; only original regional energy and L² mass
appear. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

def twoChart (a b:H) (R:ℝ):Set H:=closedBall a R ∪ closedBall b R

omit [Nontrivial H] in
theorem chart_read_mono (μ:Measure H) [μ.IsAddHaarMeasure] (g:H→ℝ) (gc:Continuous g) (non:∀x,0≤g x)
    {A:Set H} {a b:H} {R:ℝ} (ss:A⊆twoChart a b R) :
    (∫x in A,g x ∂μ)≤∫x in twoChart a b R,g x ∂μ :=
  setIntegral_mono_set (gc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)))
    (Filter.Eventually.of_forall non) (Filter.Eventually.of_forall ss)

theorem actual_local_two_ball_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (e:sphere (0:H) 1) {t L ε:ℝ} (t0:0≤t) (l50:50≤L) (ep:0<ε) (e1:ε≤1)
    (dom:∀x∈(closedBall (0:H) 1 ∪ closedBall (t • (e:H)) 1),1≤F x) :
    (β:ℝ)*μ.toSphere.real univ*(1+twoBallGain (Module.finrank ℝ H)*min t 1)*(1-ε) ≤
      (∫x in twoChart (0:H) (t • (e:H)) (2*L),‖D x‖^2 ∂μ) +
      ((β:ℝ)*50^β/ε/L^(β+2))*(∫x in twoChart (0:H) (t • (e:H)) (2*L),(F x)^2 ∂μ) :=by
  let z:=t • (e:H)
  let U:=twoChart (0:H) z (2*L)
  let E:=∫x in U,‖D x‖^2 ∂μ
  let V:=∫x in U,(F x)^2 ∂μ
  let B:=ballDirichlet μ D
  let W:=fun a:H=>∫x in closedBall a (2*L),(F x)^2 ∂μ
  let c:=((β:ℝ)*50^β)/ε/L^(β+2)
  let c':=(3/4:ℝ)*β/ε/L^(β+2)
  have l0:0<L:=by linarith
  have Econt:Continuous (fun x:H=>‖D x‖^2):=dc.norm.pow _
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have Wcont:Continuous (fun x:H=>(F x)^2):=fc.pow _
  have monE (S:Set H) (h:S⊆U):(∫x in S,‖D x‖^2 ∂μ)≤E:=chart_read_mono μ _ Econt (fun _=>sq_nonneg _) h
  have monW (S:Set H) (h:S⊆U):(∫x in S,(F x)^2 ∂μ)≤V:=chart_read_mono μ _ Wcont (fun _=>sq_nonneg _) h
  have E0:B 0 (2*L)≤E:=monE _ subset_union_left
  have Ez:B z (2*L)≤E:=monE _ subset_union_right
  have W0:W 0≤V:=monW _ subset_union_left
  have Wz:W z≤V:=monW _ subset_union_right
  have v0:0≤V:=integral_nonneg (fun _=>sq_nonneg _)
  have c0:0≤c:=by dsimp only [c];positivity
  have cp0:0≤c':=by dsimp only [c'];positivity
  have d:Module.finrank ℝ H-1=β+1:=by omega
  have vb:0≤(β:ℝ)*μ.toSphere.real univ:=mul_nonneg (Nat.cast_nonneg β) measureReal_nonneg
  have w:0≤twoBallGain (Module.finrank ℝ H):=(twoBallGain_pos Module.finrank_pos).le
  have w5:twoBallGain (Module.finrank ℝ H)≤1/5:=min_le_right ..
  have one:‖(e:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using e.property
  have rz:dist (0:H) z=t:=by simp only [z,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t0,one,mul_one]
  change _ ≤ E+c*V
  by_cases ne:t≤50
  · have near:=actual_soft_near_energy μ β bp d F D hd dc e t0 ne l50 ep e1 dom
    change (β:ℝ)*μ.toSphere.real univ*(1+polarCapShare _*t)*(1-ε)≤B 0 (2*L)+c*W 0 at near
    have le:twoBallGain (Module.finrank ℝ H)*min t 1 ≤ polarCapShare (Module.finrank ℝ H)*t :=
      (mul_le_mul_of_nonneg_left (min_le_left ..) w).trans (mul_le_mul_of_nonneg_right (min_le_left ..) t0)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (show (1:ℝ)≤1 from le_rfl) le) vb)
      (sub_nonneg.mpr e1)).trans (near.trans (add_le_add E0 (mul_le_mul_of_nonneg_left W0 c0)))
  · have sp:48<dist (0:H) z:=by rw [rz];linarith
    have l24:24≤L:=by linarith
    have A:=actual_far_soft_trace μ β bp d F D hd dc 0 l24 ep e1 (fun x h=>dom x (Or.inl h))
    have Z:=actual_far_soft_trace μ β bp d F D hd dc z l24 ep e1 (fun x h=>dom x (Or.inr h))
    change (3/4:ℝ)*β*μ.toSphere.real univ*(1-ε) ≤ B 0 24+B 0 (2*L)/8+c'*W 0 at A
    change (3/4:ℝ)*β*μ.toSphere.real univ*(1-ε) ≤ B z 24+B z (2*L)/8+c'*W z at Z
    have dj:Disjoint (closedBall (0:H) 24) (closedBall z 24):=Metric.closedBall_disjoint_closedBall (by linarith)
    have sm:B 0 24+B z 24≤E:=by
      change ballDirichlet _ _ _ _ + ballDirichlet _ _ _ _≤E
      unfold ballDirichlet
      rw [←setIntegral_union dj measurableSet_closedBall (Econt.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (Econt.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
      apply monE
      exact union_subset_union (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall (by linarith))
    have p:(50:ℝ)≤50^β:=by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤50) bp
    have cpp:(8/5:ℝ)*c'≤c:=by
      calc
        _ = ((6/5:ℝ)*β)/ε/L^(β+2):=by unfold c';ring
        _ ≤ _ :=by
          apply div_le_div_of_nonneg_right _ (pow_nonneg l0.le _)
          apply div_le_div_of_nonneg_right _ ep.le
          rw [mul_comm (6/5:ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith only [p]) (Nat.cast_nonneg β)
    have e: (6/5:ℝ)*β*μ.toSphere.real univ*(1-ε)≤E+c*V:=by
      nlinarith only [A,Z,sm,E0,Ez,mul_le_mul_of_nonneg_left W0 cp0,mul_le_mul_of_nonneg_left Wz cp0,
        mul_le_mul_of_nonneg_right cpp v0]
    have w':twoBallGain (Module.finrank ℝ H)*min t 1≤1/5:=by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (min_le_right t 1) w).trans (by simpa using w5)
    apply le_trans _ e
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (show (1:ℝ)≤1 from le_rfl) w') vb) (sub_nonneg.mpr e1)
    nlinarith only [h]

#print axioms actual_local_two_ball_energy
end KiwiLean.S0003
