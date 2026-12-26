import KiwiLean.R404.DriveTilt
import KiwiLean.R404.DriveDrift

/-! The positive tilt has expected value at most one for every
fresh round. The clock charge remains random. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical
variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A C a v : ℝ} (r : Round X i ε K A)

structure Fine (A a ε : ℝ) : Prop where
  large : 1 ≤ a
  small : a * mesh ε ≤ 1/16
  price : ∃ C, Control 0 A C ε ∧ C * mesh ε ≤ 1/8

theorem fine_eventually {ε : ℕ → ℝ} (ap : 0 ≤ A) (large : 1 ≤ a)
    (ep : ∀ n, 0 < ε n) (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Fine A a (ε n) := by
  obtain ⟨C,t,tp,test⟩ := uniform_control le_rfl ap
  filter_upwards [tiny.eventually (gt_mem_nhds tp),
    (tiny.const_mul C).eventually (gt_mem_nhds (by norm_num : C*0 < 1/8)),
    (tiny.const_mul a).eventually (gt_mem_nhds (by norm_num : a*0 < 1/16))] with n tn cn an
  exact ⟨large,an.le,C,test _ (ep n) tn.le,cn.le⟩

theorem tilt_integral (h : Fine A a ε) (vp : |v| ≤ 1) :
    (∫ ω, Real.exp (a*v*r.tip ω - 32*a^2*step r ω) ∂crit) ≤ 1 := by
  obtain ⟨C,ctl,c⟩ := h.price
  obtain ⟨m,s,low⟩ := ctl.every r
  have b : C * mesh ε ^ 3 ≤ ∫ ω, step r ω ∂crit := by
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg (mesh ε)),low]
  have first := (read_step r (fun x _ => a*v*x)).integrable (fe r)
  have second := (read_step r (fun x _ => 2*a^2*x^2)).integrable (fe r)
  have third := (read_step r (fun _ y => 16*a^2*y)).integrable (fe r)
  have one := integrable_const (μ:=crit) (1:ℝ)
  have t := (read_step r (fun x y => Real.exp (a*v*x-32*a^2*y))).integrable (fe r)
  have e := integral_mono t (((one.add first).add second).sub third) (fun ω =>
    tilt_small h.large h.small vp (r.kinetic ω).tip (r.kinetic ω).jump.elapsed
      (r.kinetic ω).jump.tick)
  simp only [Pi.add_apply,Pi.sub_apply] at e
  have one1 : Integrable (fun ω => 1+a*v*r.tip ω) crit := one.add first
  have one2 : Integrable (fun ω => 1+a*v*r.tip ω+2*a^2*r.tip ω^2) crit := one1.add second
  rw [integral_sub one2 third,integral_add one1 second,
    integral_add one first,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_const_mul,integral_const_mul] at e
  exact e.trans (tilt_mean h.large vp (m.trans b) (by linarith [(abs_le.mp s).2]))

#print axioms tilt_integral

end
end KiwiLean.R404.Triangular.Drive
