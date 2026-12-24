import KiwiLean.R411.CentralDynamics

/-! # The long-interval energy

In the oscillatory region a fixed eighth power of the width suffices.
Using a fixed integer power makes the calculation independent of the
order and avoids a trigonometric change of variable.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Set Real

variable {m : ℕ} {z : Fin m → ℝ} {K B A t : ℝ}

def J (z : Fin m → ℝ) (K B A t : ℝ) :=
  width B t^8 * (Q z t ^ 2 + flux z K B t ^ 2 / potential K B A t)

private theorem j_algebra {L x q v p w C V : ℝ} (hk : 8 ≤ K) (hl : 0 < L)
    (hx : 0 ≤ x) (hc : 0 < C) (hv : 0 ≤ V)
    (hp : p = L*v+(K+1)*x*q) (hw : L*w = -K*x*p-C*q) :
    8 * L^7 * (2*x) * (q^2+p^2/C) +
      L^8 * (2*q*v + (2*p*w*C-p^2*V)/C^2) ≤ 0 := by
  have he : 8 * L^7 * (2*x) * (q^2+p^2/C) +
      L^8 * (2*q*v + (2*p*w*C-p^2*V)/C^2) =
      -(L^7 * ((2*K-14)*x*q^2 + (2*K-16)*x*p^2/C + L*p^2*V/C^2)) := by
    field_simp
    linear_combination 2*p*C * hw - 2*q*C^2 * hp
  rw [he]
  have h1 : 0 ≤ 2*K-14 := by linarith
  have h2 : 0 ≤ 2*K-16 := by linarith
  exact neg_nonpos.mpr (by positivity)

theorem J_diff (he : Equation z K B A t) (hc : 0 < potential K B A t) :
    DifferentiableAt ℝ (J z K B A) t :=
  (((width_deriv B t).differentiableAt.pow 8).mul
    (((Q_diff z t).pow 2).add (((flux_deriv he).differentiableAt.pow 2).div
      (potential_deriv K B A t).differentiableAt hc.ne')))

theorem J_deriv_nonpos (hk : 8 ≤ K) (hb : 0 < B) (ha : 0 < A)
    (he : Equation z K B A t) (hc : 0 < potential K B A t)
    (hl : 0 < width B t) (hx : 0 ≤ coord B t) : deriv (J z K B A) t ≤ 0 := by
  have hd := ((width_deriv B t).pow 8).mul (((Q_diff z t).hasDerivAt.pow 2).add
    (((flux_deriv he).differentiableAt.hasDerivAt.pow 2).div
      (potential_deriv K B A t) hc.ne'))
  have hd := hd.deriv
  change deriv (J z K B A) t = _ at hd
  rw [hd]
  norm_num
  exact j_algebra hk hl hx hc (by positivity) rfl (flux_equation he)

theorem J_antitone {a : ℝ} (hk : 8 ≤ K) (hb : 0 < B) (ha : 0 < A)
    (he : ∀ t, Equation z K B A t) (ht : 0 < a) (hc : 0 < potential K B A a) :
    AntitoneOn (J z K B A) (Icc a B) := by
  have h1 (t : ℝ) (hx : t ∈ Icc a B) : 0 < potential K B A t := by
    refine hc.trans_le ?_
    unfold potential
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (width_mono hb ⟨ht.le,hx.1.trans hx.2⟩ ⟨ht.le.trans hx.1,hx.2⟩ hx.1) (by positivity)) le_rfl
  apply antitoneOn_of_deriv_nonpos (convex_Icc a B)
  · exact fun t hx => (J_diff (he t) (h1 t hx)).continuousAt.continuousWithinAt
  · exact fun t hx => (J_diff (he t) (h1 t (interior_subset hx))).differentiableWithinAt
  intro t hx
  have hy : t ∈ Icc a B := interior_subset hx
  have ht' := ht.trans_le hy.1
  have hz : t ∈ Icc 0 B := ⟨ht'.le,hy.2⟩
  exact J_deriv_nonpos hk hb ha (he t) (h1 t hy)
    (ht'.trans_le (width_bounds hb hz).1) (coord_bounds hb hz).1

#print axioms J_antitone
end KiwiLean.R411.Central
