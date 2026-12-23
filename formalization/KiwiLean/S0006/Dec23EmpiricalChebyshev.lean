import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.HasLaw

/-! A finite-sample Chebyshev bound with an explicit one-sample second
moment; this allows both the ambient space and sample count to vary. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology
noncomputable section

theorem iid_sum_chebyshev {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (k : ℕ) {c : ℝ} (hc : 0<c) :
    (Measure.pi (fun _ : Fin k => μ)) {w | c ≤ |(∑ i : Fin k, X (w i))-k*(∫ v, X v ∂μ)|} ≤
      ENNReal.ofReal ((k:ℝ)*(∫ v, (X v)^2 ∂μ)/c^2) := by
  let P := Measure.pi (fun _ : Fin k => μ)
  let Y : Fin k → (Fin k → Ω) → ℝ := fun i w => X (w i)
  have heval (i : Fin k) := measurePreserving_eval (fun _ : Fin k => μ) i
  have hm (i : Fin k) : MemLp (Y i) 2 P := hX.comp_measurePreserving (heval i)
  have hsum : MemLp (∑ i, Y i) 2 P := memLp_finsetSum' _ (fun i _ => hm i)
  have hi (i : Fin k) : ∫ w, Y i w ∂P = ∫ v, X v ∂μ := (heval i).hasLaw.integral_comp hX.aestronglyMeasurable
  have Hmean : (∫ w, (∑ i, Y i) w ∂P) = k*(∫ v, X v ∂μ) := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum Finset.univ (fun i _ => (hm i).integrable (by norm_num))]
    simp [hi]
  have Hvar : variance (∑ i, Y i) P = (k:ℝ)*variance X μ := by
    simpa [Y,P] using variance_sum_pi (X:=fun _ : Fin k => X) (fun _ => hX)
  have HC := meas_ge_le_variance_div_sq hsum hc
  rw [Hmean,Hvar] at HC
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (variance_le_expectation_sq hX.aestronglyMeasurable) (Nat.cast_nonneg k)) (sq_nonneg c)))
  convert HC using 1
  simp [Y,P,Finset.sum_apply]

theorem iid_mean_chebyshev {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {k : ℕ} (hk : 0<k) {eps : ℝ} (heps : 0<eps) :
    (Measure.pi (fun _ : Fin k => μ)) {w | eps ≤ |(∑ i : Fin k, X (w i))/k-(∫ v, X v ∂μ)|} ≤
      ENNReal.ofReal ((∫ v, (X v)^2 ∂μ)/(k*eps^2)) := by
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  have h := iid_sum_chebyshev μ hX k (mul_pos hkp heps)
  have eqs (w : Fin k → Ω) : |(∑ i : Fin k, X (w i))/k-(∫ v, X v ∂μ)| =
      |(∑ i : Fin k, X (w i))-k*(∫ v, X v ∂μ)|/k := by
    calc
      _ = |((∑ i : Fin k, X (w i))-k*(∫ v, X v ∂μ))/k| := by
        congr 1; field_simp
      _ = _ := by rw [abs_div,abs_of_pos hkp]
  have setEq : {w : Fin k → Ω | eps ≤ |(∑ i : Fin k, X (w i))/k-(∫ v, X v ∂μ)|} =
      {w : Fin k → Ω | (k:ℝ)*eps ≤ |(∑ i : Fin k, X (w i))-k*(∫ v, X v ∂μ)|} := by
    ext w
    change eps ≤ |(∑ i : Fin k, X (w i))/k-(∫ v, X v ∂μ)| ↔ (k:ℝ)*eps ≤ |(∑ i : Fin k, X (w i))-k*(∫ v, X v ∂μ)|
    rw [eqs w,le_div_iff₀ hkp,mul_comm eps]
  rw [setEq]
  convert h using 2
  field_simp [hkp.ne',heps.ne']

#print axioms iid_mean_chebyshev
end
end KiwiLean.S0006.Quartic
