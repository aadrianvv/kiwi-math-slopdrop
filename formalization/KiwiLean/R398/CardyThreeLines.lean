import KiwiLean.R398.CardyCubic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A two-line vertex anchor, the actual three side directions
of the equilateral triangle, and the explicit power conclusion
of the cubic stability step in CARDY §5. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex
open scoped Topology
noncomputable section

/-- Approximations to two different side lines through a vertex force
closeness to that vertex. The angular coefficient is exactly the
absolute sine between the two unit directions. -/
theorem norm_le_of_near_two_lines {u v z : ℂ} {r t η : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ang : 0 < |(u/v).im|) (h₁ : ‖z-(r:ℂ)*u‖ ≤ η) (h₂ : ‖z-(t:ℂ)*v‖ ≤ η) :
    ‖z‖ ≤ η + 2*η/|(u/v).im| := by
  have vn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  let d : ℂ := ((r:ℂ)*u-(t:ℂ)*v)/v
  have dn : ‖d‖ ≤ 2*η := by
    change ‖((r:ℂ)*u-(t:ℂ)*v)/v‖ ≤ 2*η
    rw [norm_div,hv,div_one,show (r:ℂ)*u-(t:ℂ)*v = ((r:ℂ)*u-z)+(z-(t:ℂ)*v) by ring]
    have T := norm_add_le ((r:ℂ)*u-z) (z-(t:ℂ)*v)
    rw [norm_sub_rev ((r:ℂ)*u) z] at T
    linarith only [h₁,h₂,T]
  have di : d.im = r*(u/v).im := by
    change (((r:ℂ)*u-(t:ℂ)*v)/v).im = _
    rw [show ((r:ℂ)*u-(t:ℂ)*v)/v = (r:ℂ)*(u/v)-t by field_simp [vn]]
    simp [Complex.sub_im,Complex.mul_im]
  have coord := (Complex.abs_im_le_norm d).trans dn
  rw [di,abs_mul] at coord
  have hr : |r| ≤ 2*η/|(u/v).im| := (le_div_iff₀ ang).mpr coord
  calc
    ‖z‖ = ‖(z-(r:ℂ)*u)+(r:ℂ)*u‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-(r:ℂ)*u‖ + ‖(r:ℂ)*u‖ := norm_add_le _ _
    _ ≤ η + 2*η/|(u/v).im| := by
      rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add h₁ hr

/-- A side direction of the triangle with vertices `1, τ, τ²`
is `τ^i*(τ-1)`. The estimate uses its actual line at every boundary
point, without choosing that line consistently across vertices. -/
theorem three_line_cubic_stability {τ : ℂ} (cube : τ^3 = 1) (distinct : τ ≠ 1)
    {H F : ℂ → ℂ} (hH : DiffContOnCl ℂ H (ball 0 1)) (hF : DiffContOnCl ℂ F (ball 0 1))
    {s η B δ : ℝ} (hs : 0 < s) (he : 0 < η) (hB : 0 ≤ B)
    (bound : ∀ w ∈ sphere (0:ℂ) 1, ‖H w-F w‖ ≤ B)
    (byLine : ∀ w ∈ sphere (0:ℂ) 1, ∃ (i : ℕ) (r : ℝ),
      ‖(H w-F w)-(r:ℂ)*(τ^i*(τ-1))‖ ≤ η)
    {x z : ℂ} (hx : x ∈ closedBall (0:ℂ) (1-s)) (hz : z ∈ closedBall (0:ℂ) (1-s))
    (anchored : ‖H x-F x‖ ≤ δ) :
    ‖H z-F z‖^3 ≤ δ^3 + 2*Real.exp 2*(3*(B+η)^2*η)/s := by
  obtain ⟨rot,hu,hl⟩ := equilateral_line_rotation cube distinct
  apply cubic_stability hH hF hu hs (by positivity : 0 < 3*(B+η)^2*η) _ hx hz anchored
  intro w hw
  obtain ⟨i,r,near⟩ := byLine w hw
  exact cubic_line_error hu (bound w hw) near (hl i r)

theorem power_bound_of_cube {m α β C D v : ℝ} (one : 1 ≤ m) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (bound : v^3 ≤ C*m^(-α) + D*m^(-β)) :
    v ≤ (C+D+1)*m^(-(min α β/3)) := by
  let A := C+D+1
  let b := min α β
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have powA : C+D ≤ A^3 := (by dsimp [A]; linarith : C+D ≤ A).trans (le_self_pow₀ hA (by norm_num))
  have p := zero_le_one.trans one
  have e₁ : m^(-α) ≤ m^(-b) := Real.rpow_le_rpow_of_exponent_le one (neg_le_neg (min_le_left _ _))
  have e₂ : m^(-β) ≤ m^(-b) := Real.rpow_le_rpow_of_exponent_le one (neg_le_neg (min_le_right _ _))
  have exp : (m^(-(b/3)))^3 = m^(-b) := by
    rw [← Real.rpow_natCast (m^(-(b/3))) 3,← Real.rpow_mul p]
    congr 1
    push_cast
    ring
  have huge : v^3 ≤ (A*m^(-(b/3)))^3 := calc
    v^3 ≤ C*m^(-α) + D*m^(-β) := bound
    _ ≤ C*m^(-b) + D*m^(-b) := add_le_add (mul_le_mul_of_nonneg_left e₁ cp) (mul_le_mul_of_nonneg_left e₂ dp)
    _ = (C+D)*m^(-b) := by ring
    _ ≤ A^3*m^(-b) := mul_le_mul_of_nonneg_right powA (Real.rpow_nonneg p _)
    _ = (A*m^(-(b/3)))^3 := by rw [mul_pow,exp]
  by_contra! contra
  exact (not_lt_of_ge huge) (pow_lt_pow_left₀ contra
    (mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg p _)) (by norm_num))

/-- Once a side approximation has a power error and a vertex has
a power error, the holomorphic functions are power-close uniformly
on the inner disk. This contains no discrete-observable assumptions
other than the two comparison estimates displayed in its type. -/
theorem three_line_power_stability {τ : ℂ} (cube : τ^3 = 1) (distinct : τ ≠ 1)
    {H F : ℂ → ℂ} (hH : DiffContOnCl ℂ H (ball 0 1)) (hF : DiffContOnCl ℂ F (ball 0 1))
    {m α β γ B C D : ℝ} (one : 1 ≤ m) (gpos : 0 < γ) (slack : γ < α) (βpos : 0 < β)
    (Bpos : 0 ≤ B) (Cpos : 0 < C) (Dpos : 0 ≤ D)
    (bound : ∀ w ∈ sphere (0:ℂ) 1, ‖H w-F w‖ ≤ B)
    (byLine : ∀ w ∈ sphere (0:ℂ) 1, ∃ (i : ℕ) (r : ℝ),
      ‖(H w-F w)-(r:ℂ)*(τ^i*(τ-1))‖ ≤ C*m^(-α))
    {x z : ℂ} (hx : x ∈ closedBall (0:ℂ) (1-m^(-γ))) (hz : z ∈ closedBall (0:ℂ) (1-m^(-γ)))
    (anchored : ‖H x-F x‖ ≤ D*m^(-β)) :
    let k := 2*Real.exp 2*3*(B+C)^2*C
    let a := min (3*β) (α-γ)/3
    0 < a ∧ ‖H z-F z‖ ≤ (D^3+k+1)*m^(-a) := by
  let k := 2*Real.exp 2*3*(B+C)^2*C
  let a := min (3*β) (α-γ)/3
  change 0 < a ∧ ‖H z-F z‖ ≤ (D^3+k+1)*m^(-a)
  have ap : 0 < a := div_pos (lt_min (by positivity) (sub_pos.mpr slack)) (by norm_num)
  refine ⟨ap,?_⟩
  have mp : 0 < m := zero_lt_one.trans_le one
  let s := m^(-γ)
  let η := C*m^(-α)
  let δ := D*m^(-β)
  have sp : 0 < s := Real.rpow_pos_of_pos mp _
  have ep : 0 < η := mul_pos Cpos (Real.rpow_pos_of_pos mp _)
  have αp := gpos.trans slack
  have ec : η ≤ C := by
    calc
      η ≤ C * m^(0:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one (by linarith only [αp])) Cpos.le
      _ = C := by rw [Real.rpow_zero,mul_one]
  have sq : (B+η)^2 ≤ (B+C)^2 := pow_le_pow_left₀ (add_nonneg Bpos ep.le)
    (add_le_add le_rfl ec) _
  have δeq : δ^3 = D^3*m^(-(3*β)) := by
    change (D*m^(-β))^3 = _
    rw [mul_pow,← Real.rpow_natCast (m^(-β)) 3,← Real.rpow_mul mp.le]
    congr 2
    push_cast
    ring
  have power : m^(-α)/s = m^(-(α-γ)) := by
    dsimp [s]
    rw [← Real.rpow_sub mp]
    congr 1
    ring
  have tail : 2*Real.exp 2*(3*(B+η)^2*η)/s ≤ k*m^(-(α-γ)) := calc
    _ ≤ 2*Real.exp 2*(3*(B+C)^2*η)/s :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left sq (by norm_num)) ep.le) (by positivity)) sp.le
    _ = k * (m^(-α)/s) := by unfold k η; ring
    _ = _ := by rw [power]
  have cb := three_line_cubic_stability cube distinct hH hF sp ep Bpos bound byLine hx hz anchored
  have T : ‖H z-F z‖^3 ≤ D^3*m^(-(3*β)) + k*m^(-(α-γ)) :=
    cb.trans (add_le_add (by change δ^3 ≤ _; rw [δeq]) tail)
  exact power_bound_of_cube one (pow_nonneg Dpos _) (by positivity) T

#print axioms norm_le_of_near_two_lines
#print axioms three_line_cubic_stability
#print axioms three_line_power_stability

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

