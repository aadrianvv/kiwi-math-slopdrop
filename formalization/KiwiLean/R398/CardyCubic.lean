import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The three-side stability estimate in CARDY §5. A holomorphic
function lying in a narrow horizontal strip has a derivative
bounded by strip width divided by distance from the circle. The
cubic puts all three equilateral boundary directions in that
single strip. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex
open scoped Topology
noncomputable section

private def twistedExp (F : ℂ → ℂ) (z : ℂ) := Complex.exp (F z * Complex.I)

private theorem twistedExp_diff {F : ℂ → ℂ} {U : Set ℂ} (h : DiffContOnCl ℂ F U) :
    DiffContOnCl ℂ (twistedExp F) U :=
  ⟨(h.differentiableOn.mul_const Complex.I).cexp,
    Complex.continuous_exp.comp_continuousOn (h.continuousOn.mul continuousOn_const)⟩

private theorem neg_im_max {F : ℂ → ℂ} (h : DiffContOnCl ℂ F (ball 0 1)) {ε : ℝ}
    (bound : ∀ w ∈ sphere (0:ℂ) 1, -(F w).im ≤ ε) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    -(F z).im ≤ ε := by
  apply Real.exp_le_exp.mp
  rw [← Complex.norm_exp_mul_I]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (twistedExp_diff h) _ _
  · intro w hw
    rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hw
    exact (Complex.norm_exp_mul_I (F w)).trans_le (Real.exp_le_exp.mpr (bound w hw))
  · rwa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]

/-- Maximum principle for the imaginary coordinate on the unit disk,
stated on the entire closed disk. -/
theorem abs_im_bound_of_circle {F : ℂ → ℂ} (h : DiffContOnCl ℂ F (ball 0 1)) {ε : ℝ}
    (bound : ∀ w ∈ sphere (0:ℂ) 1, |(F w).im| ≤ ε) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    |(F z).im| ≤ ε := by
  have b : -(F z).im ≤ ε := neg_im_max h (fun w hw => by
    linarith only [(abs_le.mp (bound w hw)).1]) hz
  have d : -((-F) z).im ≤ ε := neg_im_max h.neg (fun w hw => by
    simpa only [Pi.neg_apply,Complex.neg_im,neg_neg] using (abs_le.mp (bound w hw)).2) hz
  exact abs_le.mpr ⟨by linarith only [b],by simpa only [Pi.neg_apply,Complex.neg_im,neg_neg] using d⟩

/-- Elementary strip form of Cauchy's derivative estimate. Use the
exponential of the centered holomorphic function divided by the strip
width; its norm on the circle is at most `exp 2`. -/
theorem norm_deriv_le_of_im_strip {F : ℂ → ℂ} {z : ℂ} {s ε : ℝ}
    (hs : 0 < s) (he : 0 < ε) (hF : DiffContOnCl ℂ F (ball z s))
    (hb : ∀ w ∈ sphere z s, |(F w).im| ≤ ε) (hz : |(F z).im| ≤ ε) :
    ‖deriv F z‖ ≤ Real.exp 2 * ε / s := by
  let G := fun w => ((ε⁻¹:ℝ):ℂ) * (F w - F z)
  have gd : DiffContOnCl ℂ G (ball z s) :=
    ⟨(hF.sub_const (F z)).differentiableOn.const_mul ((ε⁻¹:ℝ):ℂ),
      (hF.sub_const (F z)).continuousOn.const_mul ((ε⁻¹:ℝ):ℂ)⟩
  have im (w : ℂ) : (G w).im = ε⁻¹ * ((F w).im - (F z).im) := by
    simp [G,Complex.mul_im,Complex.sub_im]
  have bd (w : ℂ) (hw : w ∈ sphere z s) : ‖twistedExp G w‖ ≤ Real.exp 2 := by
    rw [twistedExp,Complex.norm_exp_mul_I,im]
    apply Real.exp_le_exp.mpr
    rw [← div_eq_inv_mul,← neg_div]
    exact (div_le_iff₀ he).mpr (by linarith only [(abs_le.mp (hb w hw)).1,(abs_le.mp hz).2])
  have le := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs (twistedExp_diff gd) bd
  have H0 := (hF.differentiableAt isOpen_ball (mem_ball_self hs)).hasDerivAt.sub_const (F z)
  have HD := (((H0.const_mul ((ε⁻¹:ℝ):ℂ)).mul_const Complex.I).cexp)
  have dif : HasDerivAt (twistedExp G) (((ε⁻¹:ℝ):ℂ)*deriv F z*Complex.I) z := by
    change HasDerivAt (fun w : ℂ => Complex.exp (((ε⁻¹:ℝ):ℂ) * (F w-F z) * Complex.I))
      (((ε⁻¹:ℝ):ℂ)*deriv F z*Complex.I) z
    simpa only [sub_self,mul_zero,zero_mul,Complex.exp_zero,one_mul] using HD
  rw [dif.deriv,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul] at le
  have e := (div_le_iff₀ he).mp le
  convert e using 1
  ring

private theorem innerBall_sub {z : ℂ} {s : ℝ} (hz : z ∈ closedBall (0:ℂ) (1-s)) :
    ball z s ⊆ ball (0:ℂ) 1 := by
  intro w hw
  change dist w z < s at hw
  change dist z 0 ≤ 1-s at hz
  change dist w 0 < 1
  linarith only [hw,hz,dist_triangle w z 0]

theorem norm_sub_le_of_im_strip {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (ball 0 1))
    {s ε : ℝ} (hs : 0 < s) (he : 0 < ε)
    (bound : ∀ w ∈ sphere (0:ℂ) 1, |(F w).im| ≤ ε) {x y : ℂ}
    (hx : x ∈ closedBall (0:ℂ) (1-s)) (hy : y ∈ closedBall (0:ℂ) (1-s)) :
    ‖F y - F x‖ ≤ Real.exp 2 * ε / s * ‖y-x‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) _ _ (convex_closedBall 0 (1-s)) hx hy
  · intro z hz
    exact hF.differentiableAt isOpen_ball (innerBall_sub hz (mem_ball_self hs))
  · intro z hz
    have wz : z ∈ closedBall (0:ℂ) 1 := (closedBall_subset_closedBall (by linarith only [hs])) hz
    apply norm_deriv_le_of_im_strip hs he (hF.mono (innerBall_sub hz)) _ (abs_im_bound_of_circle hF bound wz)
    intro w hw
    apply abs_im_bound_of_circle hF bound
    rw [mem_closedBall]
    change dist z 0 ≤ 1-s at hz
    change dist w z = s at hw
    linarith only [hz,hw,dist_triangle w z 0]

/-- Stability given the common cubic line on the boundary and one
anchor at which the two holomorphic functions are close. -/
theorem cubic_stability {H F : ℂ → ℂ}
    (hH : DiffContOnCl ℂ H (ball 0 1)) (hF : DiffContOnCl ℂ F (ball 0 1)) {rot : ℂ} (unit : ‖rot‖ = 1)
    {s ε δ : ℝ} (hs : 0 < s) (he : 0 < ε)
    (bound : ∀ w ∈ sphere (0:ℂ) 1, |(rot*(H w-F w)^3).im| ≤ ε) {x z : ℂ}
    (hx : x ∈ closedBall (0:ℂ) (1-s)) (hz : z ∈ closedBall (0:ℂ) (1-s))
    (anchored : ‖H x-F x‖ ≤ δ) : ‖H z-F z‖^3 ≤ δ^3 + 2*Real.exp 2*ε/s := by
  let Q : ℂ → ℂ := fun w => rot*(H w-F w)^3
  have hQ : DiffContOnCl ℂ Q (ball 0 1) :=
    ⟨((hH.differentiableOn.sub hF.differentiableOn).pow 3).const_mul rot,
      ((hH.continuousOn.sub hF.continuousOn).pow 3).const_mul rot⟩
  have normQ (w : ℂ) : ‖Q w‖ = ‖H w-F w‖^3 := by
    change ‖rot*(H w-F w)^3‖ = _
    rw [norm_mul,unit,one_mul,norm_pow]
  have near := norm_sub_le_of_im_strip hQ hs he bound hx hz
  have hx' : ‖x‖ ≤ 1-s := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hz' : ‖z‖ ≤ 1-s := by simpa only [mem_closedBall,dist_zero_right] using hz
  have span : ‖z-x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hx',hz',hs])
  have jump := near.trans (mul_le_mul_of_nonneg_left span (by positivity : 0 ≤ Real.exp 2 * ε / s))
  have start : ‖Q x‖ ≤ δ^3 := by
    rw [normQ]
    exact pow_le_pow_left₀ (norm_nonneg _) anchored _
  calc
    ‖H z-F z‖^3 = ‖Q z‖ := (normQ z).symm
    _ ≤ ‖Q z-Q x‖ + ‖Q x‖ := by
      convert norm_add_le (Q z-Q x) (Q x) using 1
      rw [sub_add_cancel]
    _ ≤ (Real.exp 2 * ε / s) * 2 + δ^3 := add_le_add jump start
    _ = _ := by ring

/-- Cubing is quantitatively Lipschitz on the bounded line-error
region. This is the boundary half of the stability theorem. -/
theorem cubic_line_error {z w rot : ℂ} {B η : ℝ} (unit : ‖rot‖ = 1)
    (Bz : ‖z‖ ≤ B) (close : ‖z-w‖ ≤ η) (line : (rot*w^3).im = 0) :
    |(rot*z^3).im| ≤ 3*(B+η)^2*η := by
  have ep : 0 ≤ η := (norm_nonneg _).trans close
  have sz : ‖z‖ ≤ B+η := Bz.trans (le_add_of_nonneg_right ep)
  have sw : ‖w‖ ≤ B+η := by
    have t : ‖w‖ ≤ ‖w-z‖+‖z‖ := by
      conv_lhs => rw [show w = (w-z)+z by ring]
      exact norm_add_le _ _
    rw [norm_sub_rev] at t
    linarith only [t,close,Bz]
  have sq : ‖z^2 + z*w + w^2‖ ≤ 3*(B+η)^2 := by
    calc
      _ ≤ ‖z^2‖ + ‖z*w‖ + ‖w^2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (B+η)^2 + (B+η)*(B+η) + (B+η)^2 := by
        simp only [norm_pow,norm_mul]
        exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) sz _)
          (mul_le_mul sz sw (norm_nonneg _) ((norm_nonneg _).trans sz))) (pow_le_pow_left₀ (norm_nonneg _) sw _)
      _ = _ := by ring
  calc
    |(rot*z^3).im| = |(rot*(z^3-w^3)).im| := by rw [mul_sub,Complex.sub_im,line,sub_zero]
    _ ≤ ‖rot*(z^3-w^3)‖ := Complex.abs_im_le_norm _
    _ = ‖z-w‖ * ‖z^2+z*w+w^2‖ := by
      rw [norm_mul,unit,one_mul,show z^3-w^3=(z-w)*(z^2+z*w+w^2) by ring,norm_mul]
    _ ≤ η*(3*(B+η)^2) := mul_le_mul close sq (norm_nonneg _) ep
    _ = _ := mul_comm _ _

/-- Multiply by a unit factor to make the cubes of all three
directions of the equilateral triangle real. The scalar `r`
parameterizes the whole side line. -/
theorem equilateral_line_rotation {τ : ℂ} (cube : τ^3 = 1) (distinct : τ ≠ 1) :
    ∃ rot : ℂ, ‖rot‖ = 1 ∧ ∀ (i : ℕ) (r : ℝ), (rot*((r:ℂ)*(τ^i*(τ-1)))^3).im = 0 := by
  let d := (τ-1)^3
  have dz : d ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr distinct)
  let rot : ℂ := d⁻¹*(‖d‖:ℂ)
  have act : rot*d = (‖d‖:ℂ) := by
    change (d⁻¹*(‖d‖:ℂ))*d = (‖d‖:ℂ)
    rw [mul_comm _ (‖d‖:ℂ),mul_assoc,inv_mul_cancel₀ dz,mul_one]
  refine ⟨rot,?_,?_⟩
  · change ‖d⁻¹*(‖d‖:ℂ)‖ = 1
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr dz)]
  · intro i r
    have power : (τ^i)^3 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,cube,one_pow]
    rw [mul_pow,mul_pow,power,one_mul,show (τ-1)^3=d by rfl,
      show rot*((r:ℂ)^3*d) = (r:ℂ)^3*(rot*d) by ring]
    rw [act,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_im]

#print axioms norm_deriv_le_of_im_strip
#print axioms cubic_stability
#print axioms cubic_line_error
#print axioms equilateral_line_rotation

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

