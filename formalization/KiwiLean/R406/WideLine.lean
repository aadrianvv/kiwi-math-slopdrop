import Mathlib.Analysis.Real.Pi.Bounds
import KiwiLean.R406.WideMass

/-! Local uniform convergence controls the horizontal sides of the comparison rectangle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


def line (b x : ℝ) : ℂ := ↑x - ↑b * Complex.I

@[simp] theorem line_re (b x : ℝ) : (line b x).re = x := by simp [line]
@[simp] theorem line_im (b x : ℝ) : (line b x).im = -b := by simp [line]

theorem line_mem {b : ℝ} (p : 0 < b) (l : b < 1/2) (x : ℝ) :
    shift (line b x) ∈ Scaling.strip π := by
  change |(shift (line b x)).im| < π
  rw [shift_im,line_im]
  exact abs_lt.mpr ⟨by linarith [Real.pi_gt_three], by linarith⟩

def Profile (g : ℂ → ℂ) (r L : ℝ → ℝ) (ρ C : ℝ) (u : Filter ℝ) :=
  TendstoLocallyUniformlyOn (fun n => data g (r n) (L n))
    (fun z => C * exp (ρ*z.re) * cos (ρ*z.im)) u (Scaling.strip π)

theorem Frame.limit {g : ℂ → ℂ} {r L : ℝ → ℝ} {u : Filter ℝ} {ρ C K : ℝ}
    (P : Frame ρ C K) (h : Profile g r L ρ C u) :
    ∀ᶠ n in u, ∀ x : ℝ, |x| ≤ 1 →
      data g (r n) (L n) (shift (line P.b x)) ≤ roof (C*cos (ρ*π)) P.B P.D x P.b - P.ε := by
  let f := fun x => shift (line P.b x)
  have c : Continuous f := by unfold f shift line;fun_prop
  have k := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).image c
  have sub : f '' Icc (-1) 1 ⊆ Scaling.strip π := by
    rintro _ ⟨x,_,rfl⟩
    exact line_mem P.bp P.bl x
  unfold Profile at h
  have a := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k).mp (h.mono sub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a _ P.ep] with n hn
  intro x hx
  have b := hn (f x) (mem_image_of_mem f (abs_le.mp hx))
  simp only [f,shift_re,shift_im,line_re,line_im,neg_add_eq_sub,Real.dist_eq] at b
  linarith [(abs_lt.mp b).1,P.lid x hx]

end Wide
end KiwiLean.R406
