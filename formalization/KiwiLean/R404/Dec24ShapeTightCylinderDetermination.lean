import KiwiLean.R404.Dec24ShapeCylinderAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! K1613, §3: use compact Stone–Weierstrass for each outer test, then
clip the finite-cylinder approximant globally before paying the outside
support tail. No uniform bound on the un-clipped polynomial is needed. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

private theorem clamp_error {a b M : ℝ} (ha : |a|≤M) :
    |a-max (-M) (min b M)|≤|a-b| := by
  have ar := abs_le.mp ha
  have hM : 0≤M := (abs_nonneg _).trans ha
  have hab := abs_le.mp (show |a-b|≤|a-b| from le_rfl)
  by_cases hb : b≤M
  · rw [min_eq_left hb]
    by_cases h : -M≤b
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]
      apply abs_le.mpr
      constructor <;> linarith
  · rw [min_eq_right (le_of_not_ge hb),max_eq_right (by linarith)]
    apply abs_le.mpr
    constructor <;> linarith

private def clippedCylinder {X : Type*} [TopologicalSpace X] (g : C(X,ℝ)) (M : ℝ) (hM : 0≤M) :
    BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-M) (min (g x) M))
    (continuous_const.max (g.continuous.min continuous_const)) M
    (fun x => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩)

private theorem clipped_integral_error {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : BoundedContinuousFunction X ℝ) {K : Set X} (hK : IsCompact K) {M ε : ℝ}
    (_hM : 0≤M) (hε : 0≤ε) (bf : ∀ x, |f x|≤M) (bg : ∀ x, |g x|≤M)
    (near : ∀ x∈K, |f x-g x|≤ε) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)|≤ε+2*M*μ.real Kᶜ := by
  let B := Kᶜ
  have mB : MeasurableSet B := hK.isClosed.measurableSet.compl
  have p (x : X) : |f x-g x|≤ ε+B.indicator (fun _ => 2*M) x := by
    by_cases hx : x∈K
    · have hnot : x∉B := by simpa [B] using hx
      rw [indicator_of_notMem hnot,add_zero]
      exact near x hx
    · rw [indicator_of_mem (show x∈B from hx)]
      linarith [abs_sub (f x) (g x),bf x,bg x]
  rw [←integral_sub (f.integrable μ) (g.integrable μ)]
  calc
    _ ≤ ∫ x, |f x-g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ε+B.indicator (fun _ => 2*M) x ∂μ := integral_mono
      ((f.integrable μ).sub (g.integrable μ)).abs
      ((integrable_const ε).add ((integrable_const (2*M)).indicator mB)) p
    _ = _ := by
      rw [integral_add (integrable_const ε) ((integrable_const (2*M)).indicator mB),integral_const,
        integral_indicator mB,integral_const]
      simp only [measureReal_def,measure_univ,ENNReal.toReal_one,Measure.restrict_apply_univ,smul_eq_mul,one_mul]
      congr 1; rw [show B=Kᶜ from rfl, mul_comm]

theorem tight_cylinders_determine_expectations {X I : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (e : I→C(X,ℝ))
    (sep : ∀ x y : X, x≠y → ∃ i, e i x≠e i y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (tight : ∀ δ>0, ∃ K : Set X, IsCompact K ∧ μ.real Kᶜ≤δ ∧ ν.real Kᶜ≤δ)
    (cyl : ∀ (n : ℕ) (a : Fin n→I) (ψ : BoundedContinuousFunction (Fin n→ℝ) ℝ),
      (∫ x, ψ (finiteRead e a x) ∂μ)=(∫ x, ψ (finiteRead e a x) ∂ν)) :
    ∀ f : BoundedContinuousFunction X ℝ, (∫ x, f x ∂μ)=(∫ x, f x ∂ν) := by
  intro f
  apply eq_of_abs_sub_le_all
  intro ε hε
  let M := ‖f‖
  have hM : 0≤M := norm_nonneg _
  let δ := ε/(8*(M+1))
  have dp : 0<δ := by dsimp [δ]; positivity
  have small : 2*M*δ≤ε/4 := by
    dsimp [δ]
    have hp : 0<8*(M+1) := by positivity
    apply (le_div_iff₀ (show (0:ℝ)<4 by norm_num)).mpr
    calc
      _ ≤ (ε/(8*(M+1)))*(8*(M+1)) := by
        have he : 8*M≤8*(M+1) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left he (div_nonneg hε.le hp.le)]
      _ = ε := div_mul_cancel₀ _ hp.ne'
  obtain ⟨K,hK,hm,hn⟩ := tight δ dp
  obtain ⟨n,a,ψ,hψ⟩ := finite_cylinder_approximation e sep f.toContinuousMap hK (show 0<ε/4 by positivity)
  let ψ' := clippedCylinder ψ M hM
  let g := ψ'.compContinuous (finiteRead e a)
  have bf (x : X) : |f x|≤M := by rw [←Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  have bg (x : X) : |g x|≤M := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have near (x : X) (hx : x∈K) : |f x-g x|≤ε/4 := by
    have H := hψ x hx
    rw [Real.norm_eq_abs,abs_sub_comm] at H
    exact (clamp_error (b:=ψ (finiteRead e a x)) (bf x)).trans H.le
  have Hm := clipped_integral_error μ f g hK hM (show 0≤ε/4 by positivity) bf bg near
  have Hn := clipped_integral_error ν f g hK hM (show 0≤ε/4 by positivity) bf bg near
  have eq : (∫ x, g x ∂μ)=(∫ x, g x ∂ν) := cyl n a ψ'
  rw [←eq] at Hn
  let a' := ∫ x, f x ∂μ
  let b' := ∫ x, g x ∂μ
  let d' := ∫ x, f x ∂ν
  change |a'-d'|≤ε
  have E : a'-d'=(a'-b')-(d'-b') := by ring
  rw [E]
  calc
    _ ≤ |a'-b'|+|d'-b'| := abs_sub ..
    _ ≤ (ε/4+2*M*μ.real Kᶜ)+(ε/4+2*M*ν.real Kᶜ) := add_le_add Hm Hn
    _ ≤ ε := by linarith [mul_le_mul_of_nonneg_left hm (show 0≤2*M by positivity),
      mul_le_mul_of_nonneg_left hn (show 0≤2*M by positivity)]

#print axioms tight_cylinders_determine_expectations
end KiwiLean.R404.Shape
end
