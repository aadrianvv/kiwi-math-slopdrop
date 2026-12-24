import KiwiLean.R007.FiniteBlockPrice
import KiwiLean.R007.CentralShellGeometry
/-! A Gaussian shell is the *union* of left and right interval pieces.
Two uniform single-interval supports and positive association yield p²,
uniformly in their position and even when the two pieces meet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law
theorem central_shell_support : ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ {T : ℝ}, 1≤T →
    ∀ {ι : Type} [Countable ι] (t : ι → ℝ) (s : ℝ) (j : ℕ), (∀ i, t i∈Icc 0 T) →
      (∀ i, ⌊|t i-s|⌋₊=j) → p ≤ P.real {w | ∀ i, J (interior T (t i)) w ≤ -1} := by
  obtain ⟨p,hp,h1,H⟩ := uniform_unit_support law
  refine ⟨p*p,mul_pos hp hp,by nlinarith only [mul_le_mul h1 h1 hp.le zero_le_one],?_⟩
  intro T hT ι _ t s j ht hj
  have one {κ : Type} [Countable κ] (u : κ → ℝ) {a : ℝ} (ha : 0≤a) (ha' : a+1≤T)
      (hu : ∀ i, u i∈Icc a (a+1)) : p ≤ P.real {w | ∀ i, J (interior T (u i)) w ≤ -1} := by
    have K := H ha ha' (fun i => u i-a) (fun i => ⟨by linarith [(hu i).1],by linarith [(hu i).2]⟩)
    simpa only [show ∀ x : ℝ, a+(x-a)=x by intro x;ring] using K
  let left (i : ι) := t i ≤ s
  let u := fun i : {i // left i} => t i
  let v := fun i : {i // ¬left i} => t i
  have bL := clamped_good hT (s-j-1)
  have bR := clamped_good hT (s+j)
  have L := one u bL.1 bL.2 (fun i => center_left (ht i) i.property (hj i))
  have R := one v bR.1 bR.2 (fun i => center_right (ht i) (le_of_not_ge i.property) (hj i))
  let X := fun z : ℝ => ⇑(J (interior T z))
  have S := countable_association (eval_process law (interior T)) (fun _ => eval_meas J _)
    (fun _ => eval_mean law _) (finite_covariance_nonnegative law T) u v (fun _ => -1) (fun _ => -1)
  apply (mul_le_mul L R hp.le ENNReal.toReal_nonneg).trans
  refine S.trans (measureReal_mono ?_ (measure_ne_top P _))
  rintro w ⟨wl,wr⟩ i
  by_cases z : left i
  · exact wl ⟨i,z⟩
  · exact wr ⟨i,z⟩
#print axioms central_shell_support
end KiwiLean.R007.Gaussian
