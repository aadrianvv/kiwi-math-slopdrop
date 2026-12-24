import KiwiLean.R411.CentralInterpolation

/-! # The polynomial oscillator in the t coordinate

The momentum variable `flux` is the weighted derivative of the transformed
solution. The two first-order identities below avoid switching coordinates
at the endpoints or dividing by a zero of Q.
-/

noncomputable section
namespace KiwiLean.R411.Central
open Set Real

variable {m : ℕ} {z : Fin m → ℝ} {K B A t : ℝ}

def flux (z : Fin m → ℝ) (K B t : ℝ) :=
  width B t * deriv (Q z) t + (K+1)*coord B t*Q z t

def potential (K B A t : ℝ) :=
  (A+(K+1)^2/B)*width B t - K*(K+1)

theorem width_deriv (B t : ℝ) : HasDerivAt (width B) (2*coord B t) t := by
  have hh := (hasDerivAt_id' t).mul (((hasDerivAt_id' t).div_const B).const_sub 2)
  convert hh using 1
  · rfl
  unfold coord
  ring

theorem width_mono (hb : 0 < B) : MonotoneOn (width B) (Icc 0 B) := by
  intro s hs t ht hst
  have h : 0 ≤ (t-s)*(2*B-s-t) :=
    mul_nonneg (sub_nonneg.mpr hst) (by linarith [hs.2,ht.2])
  unfold width
  field_simp
  linarith

theorem coord_bounds (hb : 0 < B) (ht : t ∈ Icc 0 B) :
    0 ≤ coord B t ∧ coord B t ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one hb).mpr ht.2), sub_le_self _ (div_nonneg ht.1 hb.le)⟩

theorem width_bounds (hb : 0 < B) (ht : t ∈ Icc 0 B) :
    t ≤ width B t ∧ width B t ≤ 2*t := by
  obtain ⟨h,g⟩ := coord_bounds hb ht
  unfold coord at h g
  unfold width
  constructor <;> nlinarith [ht.1]

theorem potential_eq (K B A t : ℝ) :
    potential K B A t = (A+(K+1)/B)*width B t-K*(K+1)*coord B t^2 := by
  unfold potential width coord
  ring

theorem potential_deriv (K B A t : ℝ) :
    HasDerivAt (potential K B A) ((A+(K+1)^2/B)*(2*coord B t)) t :=
  ((width_deriv B t).const_mul _).sub_const _

theorem flux_deriv (he : Equation z K B A t) :
    HasDerivAt (flux z K B)
      (-K * coord B t * deriv (Q z) t - (A+(K+1)/B)*Q z t) t := by
  have h1 := (width_deriv B t).mul (Q_deriv_diff z t).hasDerivAt
  have h2 := ((((hasDerivAt_id' t).div_const B).const_sub 1).const_mul (K+1)).mul
    (Q_diff z t).hasDerivAt
  convert h1.add h2 using 1
  · rfl
  unfold Equation coord at he
  unfold coord
  linear_combination -he

theorem flux_equation (he : Equation z K B A t) :
    width B t * deriv (flux z K B) t =
      -K*coord B t*flux z K B t - potential K B A t * Q z t := by
  rw [(flux_deriv he).deriv,potential_eq,flux]
  ring

theorem P_deriv (ha : 0 < A) (he : Equation z K B A t) :
    HasDerivAt (P z A B) (-4*(K+1)*coord B t*deriv (Q z) t^2/A) t := by
  have h1 := (Q_diff z t).hasDerivAt.pow 2
  have h2 := ((width_deriv B t).div_const A).mul ((Q_deriv_diff z t).hasDerivAt.pow 2)
  convert h1.add h2 using 1
  · rfl
  norm_num
  unfold Equation at he
  field_simp
  linear_combination -(2 * deriv (Q z) t) * he

theorem P_antitone (hk : 0 ≤ K) (hb : 0 < B) (ha : 0 < A)
    (he : ∀ t, Equation z K B A t) : AntitoneOn (P z A B) (Icc 0 B) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 B)
  · exact fun t _ => (P_deriv ha (he t)).continuousAt.continuousWithinAt
  · exact fun t _ => (P_deriv ha (he t)).differentiableAt.differentiableWithinAt
  intro t ht
  have hx := (coord_bounds hb (interior_subset ht)).1
  rw [(P_deriv ha (he t)).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (by positivity)) hx) (sq_nonneg _)) ha.le

#print axioms flux_equation
#print axioms P_antitone
end KiwiLean.R411.Central
