import KiwiLean.R404.DriveControl

/-! Integration cancels the leading terms in a single
compensated factor, including the random time increment. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "ν₀" => siteLaw critical
variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A C L a : ℝ} (r : Round X i ε K A)

theorem read_step {α : Type*} (g : ℝ → ℝ → α) :
    Reads (X i).sites (fun ω => g (r.tip ω) (step r ω)) := by
  intro ω ν he
  simp only [Round.tip,step,Function.comp_apply,Round.dest,read_round r ω ν he]

theorem mean_drift (a : ℝ) :
    (∫ ω, drift a (r.tip ω) (step r ω) ∂ν₀) =
      Complex.I * a * ↑(∫ ω, r.tip ω ∂ν₀) -
      (a:ℂ)^2/2 * ↑((∫ ω, r.tip ω^2 ∂ν₀) - 6*(∫ ω, step r ω ∂ν₀)) := by
  let f := fun ω => r.tip ω^2 - 6*step r ω
  have p : Integrable (fun ω => (r.tip ω:ℂ)) ν₀ := ((read_step r (fun x _ => x)).integrable (fe r)).ofReal
  have q : Integrable (fun ω => (f ω:ℂ)) ν₀ := ((read_step r (fun x y => x^2-6*y)).integrable (fe r)).ofReal
  have eq (ω) : drift a (r.tip ω) (step r ω) =
      Complex.I * a * (r.tip ω:ℂ) - (a:ℂ)^2/2 * (f ω:ℂ) := by
    simp [drift,f]
  have cast (g : Config → ℝ) : (∫ ω, (g ω:ℂ) ∂ν₀) = ↑(∫ ω, g ω ∂ν₀) :=
    integral_ofReal (𝕜:=ℂ) (μ:=ν₀) (f:=g)
  simp_rw [eq]
  rw [integral_sub (p.const_mul _) (q.const_mul _),integral_const_mul,integral_const_mul,
    cast r.tip,cast f]
  unfold f
  rw [integral_sub ((read_step r (fun x _ => x^2)).integrable (fe r))
    ((read_step r (fun _ y => 6*y)).integrable (fe r)),integral_const_mul]

theorem drift_bound (h : Control L A C ε) (ap : |a| ≤ L) :
    ‖∫ ω, drift a (r.tip ω) (step r ω) ∂ν₀‖ ≤ (L+L^2/2)*(C * mesh ε ^ 3) := by
  rw [mean_drift]
  obtain ⟨p,q,_⟩ := h.every r
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,add_mul]
  exact add_le_add (mul_le_mul ap p (abs_nonneg _) h.lp)
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ap 2)
      (by norm_num)) q (abs_nonneg _) (by positivity))

#print axioms drift_bound

end
end KiwiLean.R404.Triangular.Drive
