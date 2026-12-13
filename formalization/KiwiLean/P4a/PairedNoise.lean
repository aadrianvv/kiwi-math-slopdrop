import KiwiLean.P4a.WhiteMarginal
import KiwiLean.P4a.LampertiNoise

/-! Realize the two slow filters with independent entire driving Gaussian
fields. Their sum recovers the prescribed stationary log-time covariance. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Filter Isonormal
open scoped RealInnerProductSpace
noncomputable section

def driveL : Driving →ₗᵢ[ℝ] Paired where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (Driving × Driving)).symm.toLinearMap.comp
    (LinearMap.inl ℝ Driving Driving)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x,(0:Driving))‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      WithLp.prod_inner_apply]
    simp

def driveR : Driving →ₗᵢ[ℝ] Paired where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (Driving × Driving)).symm.toLinearMap.comp
    (LinearMap.inr ℝ Driving Driving)
  norm_map' x := by
    change ‖WithLp.toLp 2 ((0:Driving),x)‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      WithLp.prod_inner_apply]
    simp

theorem drive_orthogonal (x y : Driving) : ⟪driveL x,driveR y⟫ = 0 := by
  change ⟪WithLp.toLp 2 (x,(0:Driving)),WithLp.toLp 2 ((0:Driving),y)⟫ = _
  rw [WithLp.prod_inner_apply]
  simp

variable {Ω ι κ : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] Lp ℝ 2 P} {H : ℝ}

theorem branch_law (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (L : Driving →ₗᵢ[ℝ] Paired) (x : Driving) :
    HasLaw ⇑((J.comp L) x) (gaussianReal 0 (‖x‖₊^2)) P := by
  change HasLaw ⇑(J (L x)) _ _
  simpa only [LinearIsometry.nnnorm_map] using hJ (L x)

theorem branches_indep (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → Driving) (v : κ → Driving) :
    IndepFun (fun ω i ↦ (J.comp driveL) (u i) ω)
      (fun ω j ↦ (J.comp driveR) (v j) ω) P :=
  eval_indep hJ (driveL ∘ u) (driveR ∘ v) (fun _ _ ↦ drive_orthogonal _ _)

theorem states_indep (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → Causal) (v : κ → Causal) :
    IndepFun (fun ω s ↦ state (J.comp driveL) u s ω)
      (fun ω s ↦ state (J.comp driveR) v s ω) P := by
  have hi := branches_indep hJ (fun p : ℝ × ι ↦ (u p.2).load p.1)
    (fun p : ℝ × κ ↦ (v p.2).load p.1)
  have hm {A : Type} : Measurable (fun (f : ℝ × A → ℝ) s i ↦ f (s,i)) :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (s,i)
  exact hi.comp (hm (A := ι)) (hm (A := κ))

theorem mixed_read (J : Paired →ₗᵢ[ℝ] Lp ℝ 2 P) (h₀ : 0 < H) (h₁ : H < 1)
    (hh : 1/2 < H) (s : ℝ) :
    J (lampertiLoad h₀ h₁ s) =
      (J.comp driveL) ((slowPulse hh h₁ h₀ h₁.le (show (0:ℝ) < 1/2 by norm_num)).load s) +
      (J.comp driveR) ((slowPulse hh h₁ (sub_pos.mpr h₁) (sub_le_self 1 h₀.le) h₀).load s) := by
  have he (x y : Driving) : WithLp.toLp 2 (x,y) = driveL x + driveR y := by
    change _ = WithLp.toLp 2 (x,(0:Driving)) + WithLp.toLp 2 ((0:Driving),y)
    apply WithLp.ofLp_injective
    change (x,y) = (x+0,0+y)
    simp
  rw [lampertiLoad,dite_eq_right hh.not_ge,he,map_add]
  rfl

#print axioms states_indep
#print axioms mixed_read
end
end KiwiLean.P4a
