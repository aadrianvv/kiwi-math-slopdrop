import KiwiLean.R404.TriangularFourPower
/-! The ordinary all-box four-arm bound and a scalar shrinking-window budget, before any rectangle crossing construction. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Real KiwiLean.R398.Arm Pivotal
open scoped Topology
/-- The raw input contains no triple arms, conditional probabilities,
positive crossings or Fourier observations. The bound is required up to
2R for each ordinary probability parameter in the indicated window. -/
def UniformFourBoxWindow (Λ K : ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) → FourPower p R K

theorem finite_radius_budget {C Λ b₀ e:ℝ} (C0:0≤C) (Λ0:0≤Λ) (b0:0<b₀) (e0:0<e):
    ∃ b:ℝ,0<b ∧ b≤b₀ ∧ Λ*C*b^(3/4:ℝ)≤e := by
  let L:=Λ*C+1
  let b:=min b₀ ((e/L)^(4/3:ℝ))
  have Lp:0<L:=by unfold L; positivity
  have bpos:0<b:=lt_min b0 (Real.rpow_pos_of_pos (div_pos e0 Lp) _)
  have pay:b^(3/4:ℝ)≤e/L:=by
    calc _ ≤ ((e/L)^(4/3:ℝ))^(3/4:ℝ):=Real.rpow_le_rpow bpos.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [←Real.rpow_mul (div_pos e0 Lp).le,show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  refine ⟨b,bpos,min_le_left _ _,?_⟩
  exact (mul_le_mul (by unfold L; linarith : Λ*C≤L) pay (Real.rpow_nonneg bpos.le _) Lp.le).trans_eq (by field_simp [Lp.ne'])

end KiwiLean.R404.Triangular
end
