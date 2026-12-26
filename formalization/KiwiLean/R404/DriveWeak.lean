import KiwiLean.R404.DriveLimit
import KiwiLean.R404.DriveGaussian

/-! Weak convergence for arbitrary bounded predictable frequencies.
The common evaluation horizon includes the deterministic allowance
for one last mesh-sized round past the target clock. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open ProbabilityTheory
local notation "crit" => siteLaw critical

def normal (T : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (6*T.toNNReal),inferInstance⟩

theorem normal_char {T : ℝ} (tp : 0 ≤ T) (t : ℝ) :
    charFun ((normal T) : Measure ℝ) t = Complex.exp (-3*(t:ℂ)^2*T) := by
  change charFun (gaussianReal 0 (6*T.toNNReal)) t = _
  rw [charFun_gaussianReal,NNReal.coe_mul,Real.coe_toNNReal _ tp]
  push_cast
  ring_nf

theorem gaussian_limit (X : ℕ → Config → ℝ × ℝ) (m : ∀ n, Measurable (X n))
    (S : ℕ → ℝ) (hi : ∀ n ω, (X n ω).2 ≤ S n)
    {T : ℝ} (tp : 0 ≤ T) (endpt : Tendsto S atTop (𝓝 T))
    (comp : ∀ t : ℝ, Tendsto (fun n => ∫ ω, factor t (X n ω).1 (X n ω).2 ∂crit)
      atTop (𝓝 1)) :
    Tendsto (fun n => law (X n) (m n) (S n)) atTop (𝓝 (normal T)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  rw [normal_char tp]
  simp_rw [boost (m _) (hi _) t]
  have first := (Complex.continuous_exp.tendsto _).comp
    ((Complex.continuous_ofReal.tendsto T |>.comp endpt).const_mul (-3*(t:ℂ)^2))
  simpa only [Function.comp_def,mul_one] using first.mul (comp t)

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, Plan (U n) (ε n) K A M b) (fin : ∀ n, (U n).Finite)

def laws (T : ℝ) (f : ∀ n, ℕ → (P n).pos → ℝ) (n : ℕ) :=
  law (sample (P n) T (f n)) (sample_measurable _ _ _ (fin n)) (T + 2*mesh (ε n)^2)

theorem weak (ap : 0 ≤ A) (ep : ∀ n, 0 < ε n)
    (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    {T : ℝ} (tp : 0 ≤ T) (f : ∀ n, ℕ → (P n).pos → ℝ)
    (sm : ∀ n j y, |f n j y| ≤ 1) :
    Tendsto (laws P fin T f) atTop (𝓝 (normal T)) := by
  refine gaussian_limit _ _ _ (fun n => limit_clock (P n) T (f n) tp (sm n)) tp ?_
    (weighted_limit P ap ep tiny T f sm)
  simpa using ((tiny.pow 2).const_mul 2).const_add T

#print axioms weak

end
end KiwiLean.R404.Triangular.Drive
