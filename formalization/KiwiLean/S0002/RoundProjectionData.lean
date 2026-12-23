import KiwiLean.S0002.FirstModeProjection
import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Spectral localization for the actual centrally symmetric loop in Euclidean
three-space. Neither vanishing Fourier coefficients nor closeness to a
specified great circle is assumed of the loop. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Finset Pullback Jacobi
open scoped Interval Topology InnerProductSpace
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def component (c : RoundSpeedLoop E3) (i : Fin 3) (x : ℝ) := c.curve x i
def residual (c : RoundSpeedLoop E3) (i : Fin 3) := firstRemainder (component c i)
def ellipseCoef₁ (c : RoundSpeedLoop E3) : E3 :=
  WithLp.toLp 2 fun i ↦ (firstPair (component c i)).1
def ellipseCoef₂ (c : RoundSpeedLoop E3) : E3 :=
  WithLp.toLp 2 fun i ↦ (firstPair (component c i)).2
def ellipse (c : RoundSpeedLoop E3) (x : ℝ) := cos x • ellipseCoef₁ c+sin x • ellipseCoef₂ c

theorem comp_ac (c : RoundSpeedLoop E3) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (component c i) 0 period :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval c.ac

theorem comp_anti (c : RoundSpeedLoop E3) (i : Fin 3) :
    Function.Antiperiodic (component c i) π := fun t ↦ by
  dsimp [component];rw [c.anti];rfl

theorem comp_deriv (c : RoundSpeedLoop E3) (i : Fin 3) :
    deriv (component c i)=ᵐ[dμ] (fun t ↦ deriv c.curve t i) := by
  filter_upwards [c.speed_ae] with t ht
  have hn : deriv c.curve t≠0 := by intro z;rw [z,norm_zero] at ht;exact c.pos.ne ht
  have h := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h).deriv

theorem comp_energy (c : RoundSpeedLoop E3) (i : Fin 3) : MemLp (deriv (component c i)) 2 dμ := by
  apply MemLp.of_bound (stronglyMeasurable_deriv _).aestronglyMeasurable c.speed
  filter_upwards [c.speed_ae,comp_deriv c i] with t ht he
  rw [he,←ht]
  exact PiLp.norm_apply_le _ _

private lemma sq_int {f : ℝ→ℝ} (h : MemLp f 2 dμ) :
    IntervalIntegrable (fun x ↦ f x^2) volume 0 period :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr h.integrable_sq

/-- Exact normalization of total round kinetic and position integrals,
for genuine AC sphere curves of constant positive round speed. -/
theorem round_parseval_data (c : RoundSpeedLoop E3) :
    (∑i : Fin 3,∫ t in (0:ℝ)..period,(deriv (component c i) t)^2)=period*c.speed^2 ∧
    (∑i : Fin 3,∫ t in (0:ℝ)..period,component c i t^2)=period := by
  constructor
  · rw [←intervalIntegral.integral_finsetSum (fun i _ ↦ sq_int (comp_energy c i))]
    calc
      _ = ∫ _ in (0:ℝ)..period,c.speed^2 := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le (by positivity)]
        have all : ∀ᵐ t ∂dμ,∀i,deriv (component c i) t=deriv c.curve t i :=
          (ae_all_iff).mpr (comp_deriv c)
        filter_upwards [all,c.speed_ae] with t ht hv
        simp_rw [ht,←EuclideanSpace.real_norm_sq_eq,hv]
      _ = _ := by simp
  · rw [←intervalIntegral.integral_finsetSum (fun i _ ↦ sq_int (hL2_of_ac (comp_ac c i)))]
    calc
      _ = ∫ _ in (0:ℝ)..period,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t _;dsimp [component];rw [←EuclideanSpace.real_norm_sq_eq,c.unit];norm_num
      _ = _ := by simp

#print axioms round_parseval_data
end
end KiwiLean.S0002.Spectral
