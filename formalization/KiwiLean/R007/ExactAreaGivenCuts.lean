import KiwiLean.R007.ExactAreaGaussianMGF
import KiwiLean.R007.ExactTemperatureCLTRatio

/-! The exact-area Gibbs fluctuations retain the same Gaussian moment
generating function under the *rare all-ranks sign event*. The Gibbs
area and sign event are not independent. The proof uses the genuine
near-temperature survival ratio, before any exact-size conditioning. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

def gaussianTilt (t M : ℝ) : ℝ := if |t / sqrt M| < 1 / 2 then (1 - t / sqrt M)⁻¹ else 1

theorem gaussianTilt_pos (t M : ℝ) : 0 < gaussianTilt t M := by
  unfold gaussianTilt; split_ifs with h
  · apply inv_pos.mpr; linarith only [(abs_lt.mp h).2]
  · norm_num

theorem gaussianTilt_bounds {t M : ℝ} (p : 0 < M) (small : |t/sqrt M| < 1/2) :
    1 / 2 ≤ gaussianTilt t M ∧ gaussianTilt t M ≤ 2 ∧
    |gaussianTilt t M - 1| ≤ 2 * |t| / sqrt M ∧
    (-1 / (gaussianTilt t M * M) - (-1 / M)) * (M * sqrt M) = t := by
  let z := t / sqrt M
  have H : -(1/2:ℝ) < z ∧ z < 1/2 := abs_lt.mp small
  have pp : 0 < 1-z := by linarith only [H.2]
  have sp := sqrt_pos.2 p
  have E : gaussianTilt t M = 1/(1-z) := by rw [gaussianTilt, ite_eq_left small,one_div]
  rw [E]
  have g : 1 / (1 - z) - 1 = z / (1 - z) := by field_simp [pp.ne']; ring
  refine ⟨(le_div_iff₀ pp).2 (by linarith only [H.1]), (div_le_iff₀ pp).2 (by linarith only [H.2]), ?_, ?_⟩
  · have absz : |z| = |t| / sqrt M := by simp only [z,abs_div,abs_of_pos sp]
    rw [g,abs_div,abs_of_pos pp,show 2 * |t| / sqrt M = 2 * (|t| / sqrt M) by ring,← absz,div_le_iff₀ pp]
    have zz : 0 ≤ |z| := abs_nonneg _
    nlinarith only[mul_nonneg zz (show 0≤1/2-z by linarith only[H.2])]
  · dsimp only[z] at *
    field_simp [p.ne',sp.ne',pp.ne']; ring

theorem actual_area_mgf_given_all_cuts
    (M : ℕ → ℝ) (d : ℕ → ℕ) (p : ∀ n, 0 < M n) (large : Tendsto M atTop atTop)
    {b : ℝ} (bp : 0 < b) (geom : Tendsto (fun n => (d n : ℝ)/M n) atTop (𝓝 b)) (t : ℝ) :
    Tendsto (fun n => (∫ v in event (d n),
       exp (t * (((sizeOfArrays (d n) v : ℝ) - typicalArea (d n) (-1/M n)) / (M n * sqrt (M n))))
         ∂pairLaw (boltzTilt (M n) (p n)) (d n)) / signPrice (p n) (d n))
      atTop (𝓝 (exp (clock b * t^2))) := by
  let a := fun n => gaussianTilt t (M n)
  have ap n : 0 < a n := gaussianTilt_pos ..
  have rt : Tendsto (fun n => sqrt (M n)) atTop atTop := Real.tendsto_sqrt_atTop.comp large
  have z0 : Tendsto (fun n => t/sqrt (M n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop rt
  have ev : ∀ᶠ n in atTop, |t/sqrt (M n)| < 1/2 := by
    exact (by simpa only[abs_zero] using z0.abs : Tendsto (fun n => |t/sqrt (M n)|) atTop (𝓝 0)).eventually_lt_const (by norm_num)
  have a1 : Tendsto a atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x:=(1:ℝ))).sub z0).inv₀ (by norm_num : (1:ℝ)-0 ≠ 0)
    simp only [sub_zero, inv_one] at H
    exact H.congr' (ev.mono fun n hn => by dsimp only [a];rw [gaussianTilt,ite_eq_left hn])
  let D := fun n => (-1/(a n*M n)-(-1/M n)) * (M n*sqrt (M n))
  have D_eq : ∀ᶠ n in atTop, D n = t := ev.mono fun n hn => (gaussianTilt_bounds (p n) hn).2.2.2
  have test : Tendsto (fun n=>(-1/(a n*M n)-(-1/M n))*M n*sqrt (M n)) atTop (𝓝 t) :=
    tendsto_const_nhds.congr' (D_eq.mono fun n h => by simpa only[D,mul_assoc] using h.symm)
  have geometry : ∀ᶠ n in atTop, 1/2 ≤ a n ∧ a n ≤ 2 ∧ b/2*M n≤d n ∧ (d n:ℝ)≤(2*b)*M n ∧
      |a n-1|≤(2*|t|)/sqrt (M n) := by
    filter_upwards [ev,geom.eventually_const_lt (show b/2<b by linarith),geom.eventually_lt_const (show b<2*b by linarith)] with n hn lo hi
    have E:=gaussianTilt_bounds (p n) hn
    exact ⟨E.1,E.2.1,((lt_div_iff₀ (p n)).mp lo).le,((div_lt_iff₀ (p n)).mp hi).le,E.2.2.1⟩
  have C:=clt_scale_temperature_ratio M a d p ap large (by positivity : 0≤2*|t|) (by positivity :0<2*b)
      (by positivity : 0<b/2) geometry
  have W:=ordinary_true_area_mgf M a d p ap large a1 bp geom test
  have out := W.mul C
  rw [mul_one] at out
  apply out.congr'
  filter_upwards [D_eq] with n hn
  have R : (boltzTilt (a n*M n) (mul_pos (ap n) (p n)):ℝ) =
    (boltzTilt (M n) (p n):ℝ)*exp (-1/(a n*M n)-(-1/M n)) := by
      unfold boltzTilt; change exp _ = exp _*exp _;rw [←exp_add];congr 1;ring
  have eq:=Switch.Thermal.actual_conditional_mgf R (d n) (typicalArea (d n) (-1/M n)) (event (d n))
  have sp := (mul_pos (p n) (sqrt_pos.2 (p n))).ne'
  have F : (fun v:ArrayPair (d n) => t*(((sizeOfArrays (d n) v:ℝ)-typicalArea (d n) (-1/M n))/(M n*sqrt (M n)))) =
    (fun v => (-1/(a n*M n)-(-1/M n))*((sizeOfArrays (d n) v:ℝ)-typicalArea (d n) (-1/M n))) := by
    have cancel (x y s:ℝ) (hs:s≠0) : (x*s)*(y/s)=x*y := by field_simp
    funext v; rw [←hn]; exact cancel _ _ _ sp
  have E:=congrArg (fun f : ArrayPair (d n) → ℝ =>
    ∫ v in event (d n), exp (f v) ∂pairLaw (boltzTilt (M n) (p n)) (d n)) F
  exact eq.symm.trans (congrArg (fun u:ℝ=>u/signPrice (p n) (d n)) E.symm)

#print axioms actual_area_mgf_given_all_cuts
end KiwiLean.R007.BlockFourier.Temperature
