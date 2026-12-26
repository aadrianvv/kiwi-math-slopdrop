import KiwiLean.R404.QuadStable
import KiwiLean.R404.QuadBuffer

/-! A practical mark criterion. After rescaling, require
mutual inclusion of all smaller homothetic copies, an interior
cone at the marked point and convergence of its physical position. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : ℕ → Set Site} {z : ℕ → ℂ} {L : ℕ → ℝ} {a : ℂ} {B : ℝ}

def Nested (V : ℕ → Set Site) (L : ℕ → ℝ) :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ n in atTop, ∀ j ≥ n,
    Fits (V n) (V j) (c*L j/L n) ∧ Fits (V j) (V n) (c*L n/L j)

theorem normal_close {u : ℕ → ℂ} (lim : Tendsto u atTop (𝓝 a)) {t δ : ℝ}
    (tp : 0 < t) (dp : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 1-c*c < δ ∧
      ∀ᶠ n in atTop, ∀ j ≥ n, dist ((c:ℂ)*u n) (u j) < t := by
  have move : Tendsto (fun c : ℝ => (c:ℂ)*a) (𝓝 1) (𝓝 a) := by
    simpa only [Complex.ofReal_one,one_mul] using
      (Complex.continuous_ofReal.tendsto 1).mul_const a
  have loss : Tendsto (fun c : ℝ => 1-c*c) (𝓝 1) (𝓝 0) := by
    simpa only [one_mul,sub_self] using
      ((show Continuous (fun c : ℝ => 1-c*c) by fun_prop).tendsto 1)
  have pick : ∀ᶠ c in 𝓝 (1:ℝ), 0 < c ∧ 1-c*c < δ ∧ dist ((c:ℂ)*a) a < t/3 :=
    Eventually.and (lt_mem_nhds zero_lt_one)
      ((loss.eventually (gt_mem_nhds dp)).and (move.eventually (ball_mem_nhds _ (by positivity))))
  obtain ⟨c,cs,cp,small,near⟩ :=
    (Eventually.and (show ∀ᶠ c in 𝓝[<] (1:ℝ), c < 1 from self_mem_nhdsWithin)
      (pick.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨N,ok⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp lim (t/3) (by positivity))
  refine ⟨c,cp,cs,small,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn j hj
  have left : dist ((c:ℂ)*u n) ((c:ℂ)*a) < t/3 := by
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (le_of_lt cs)).trans_lt (ok n hn)
  have right := ok j (hn.trans hj)
  rw [dist_comm] at right
  linarith only [left,right,near,dist_triangle ((c:ℂ)*u n) ((c:ℂ)*a) a,
    dist_triangle ((c:ℂ)*u n) a (u j)]

#print axioms normal_close

end
end KiwiLean.R404.Triangular.QuadLimit
