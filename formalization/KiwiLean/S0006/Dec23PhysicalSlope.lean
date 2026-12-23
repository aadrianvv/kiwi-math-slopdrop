import KiwiLean.S0006.Dec23QuarticMoments
import KiwiLean.S0006.Dec23RadialMoments
import KiwiLean.S0006.SamplingTransfer

/-! Exact disintegration of the second and fourth moments of the slope of a
Lebesgue-uniform point of the *original* quadratic hourglass. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set Metric WithLp
open scoped Topology ENNReal
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
set_option linter.unusedSectionVars false

def physicalBody (F : Type*) [NormedAddCommGroup F] (a : ℝ) : Set (ℝ × F) :=
  {p | ‖p.2‖^2 ≤ crossRadiusSq a p.1}
def scaledSlope (n : ℕ) (p : ℝ × F) : ℝ := scale n*p.1/‖p.2‖
def integrand (n j : ℕ) (k : ℝ) (p : ℝ × F) : ℝ :=
  if ‖p.2‖^2 ≤ crossRadiusSq (alphaN n k) p.1 then (scaledSlope n p)^(2*j) else 0
def transverseFactor (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (j : ℕ) : ℝ :=
  (Module.finrank ℝ F:ℝ)*volume.real (ball (0:F) 1)/((Module.finrank ℝ F:ℝ)-2*j)

lemma physicalBody_eq_preimage {a : ℝ} (ha : 0≤a) : physicalBody F a =
    (toLp 2) ⁻¹' {x | paramGauge a (axial (axis F)) x ≤ 1} := by
  ext ⟨z,y⟩; exact (crossover_slice_iff a z ha y).symm

lemma phys_meas (a : ℝ) : MeasurableSet (physicalBody F a) := by
  unfold physicalBody crossRadiusSq
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- The actual, unscaled signed latitude has zero mean by symmetry of
physical volume, even before integrability is used. -/
lemma sampleSlope_mean_zero (a : ℝ) :
    ∫ p : ℝ × F, p.1/‖p.2‖ ∂uniformIn (physicalBody F a) = 0 := by
  let f : ℝ × F → ℝ := (physicalBody F a).indicator (fun p => p.1/‖p.2‖)
  have he (z : ℝ) : crossRadiusSq a (-z) = crossRadiusSq a z := by
    unfold crossRadiusSq
    rw [show (-z)^2=z^2 by ring,show (-z)^4=z^4 by ring]
  let R (p : ℝ × F) := (-p.1,p.2)
  have hsym (p : ℝ × F) : R p ∈ physicalBody F a ↔ p ∈ physicalBody F a := by
    change ‖p.2‖^2 ≤ crossRadiusSq a (-p.1) ↔ ‖p.2‖^2 ≤ crossRadiusSq a p.1
    rw [he]
  have hodd (p : ℝ × F) : f (R p) = -f p := by
    dsimp only [f]
    by_cases h : p ∈ physicalBody F a
    · rw [indicator_of_mem ((hsym p).mpr h),indicator_of_mem h]
      exact neg_div _ _
    · have h' : R p ∉ physicalBody F a := fun hh => h ((hsym p).mp hh)
      rw [indicator_of_notMem h',indicator_of_notMem h,neg_zero]
  have hR : MeasurePreserving R (volume : Measure (ℝ × F)) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure F))
  have hm : Measurable f := (measurable_fst.div measurable_snd.norm).indicator (phys_meas a)
  have h : (∫ p, f (R p)) = ∫ p, f p := by
    calc _ = ∫ p, f p ∂((volume : Measure (ℝ×F)).map R) :=
             (integral_map hR.aemeasurable hm.aestronglyMeasurable).symm
         _ = _ := by rw [hR.map_eq]
  simp_rw [hodd,integral_neg] at h
  have hz : (∫ p, f p) = 0 := by linarith
  rw [uniformIn,integral_smul_measure,←integral_indicator (phys_meas a)]
  change _ • (∫ p, f p) = _
  rw [hz,smul_zero]

lemma integrand_ae (n j : ℕ) (k : ℝ) : AEStronglyMeasurable (integrand (F:=F) n j k) volume := by
  apply Measurable.aestronglyMeasurable
  unfold integrand scaledSlope
  exact Measurable.ite (phys_meas _) (by fun_prop) measurable_const

lemma integrand_nn (n j : ℕ) (k : ℝ) (p : ℝ × F) : 0 ≤ integrand n j k p := by
  unfold integrand
  split_ifs
  · exact even_pow_nonneg _ _
  · rfl

lemma scaled_arg_cancel {n : ℕ} (hn : 0<n) (z : ℝ) (k : ℝ) :
    rad n k (scale n*z) = crossRadiusSq (alphaN n k) z := by
  have hp : 0 < scale n := by unfold scale; positivity
  simp [rad,mul_div_cancel_left₀ z hp.ne']

lemma integrand_height_eq {n j : ℕ} {k z : ℝ} (hb : 0≤crossRadiusSq (alphaN n k) z) :
    (fun y : F => integrand n j k (z,y)) =
      fun y : F => (scale n*z)^(2*j)*radialCut (2*j) (sqrt (crossRadiusSq (alphaN n k) z)) ‖y‖ := by
  funext y
  have hiff := (le_sqrt (norm_nonneg y) hb)
  by_cases hh : ‖y‖^2≤crossRadiusSq (alphaN n k) z
  · change (if ‖y‖^2 ≤ crossRadiusSq (alphaN n k) z then (scale n*z/‖y‖)^(2*j) else 0) = _
    rw [ite_eq_left hh,radialCut,ite_eq_left (hiff.2 hh),div_pow,one_div,div_eq_mul_inv]
  · have hh' : ¬‖y‖≤sqrt (crossRadiusSq (alphaN n k) z) := fun h => hh (hiff.1 h)
    simp [integrand,radialCut,hh,hh']

lemma integrand_height_zero {n j : ℕ} {k z : ℝ} (hb : crossRadiusSq (alphaN n k) z<0) :
    (fun y : F => integrand n j k (z,y)) = 0 := by
  funext y
  simp [integrand,not_le.mpr (lt_of_lt_of_le hb (sq_nonneg ‖y‖))]

variable [Nontrivial F]

lemma height_integrable {n j : ℕ} (h : 2*j<Module.finrank ℝ F) (k z : ℝ) :
    Integrable (fun y : F => integrand n j k (z,y)) := by
  by_cases hb : 0≤crossRadiusSq (alphaN n k) z
  · rw [integrand_height_eq hb]; exact (radialCut_integrable (2*j) _ h).const_mul _
  · rw [integrand_height_zero (lt_of_not_ge hb)]; exact integrable_zero _ _ _

lemma sqrt_natpow_eq {b : ℝ} (hb : 0<b) (l : ℕ) :
    (sqrt b)^l=exp (((l:ℝ)/2)*log b) := by
  rw [sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hb.le,Real.rpow_def_of_pos hb]
  congr 1; ring

theorem height_integral {n j : ℕ} (hn : 0<n) (hd : Module.finrank ℝ F+1=n)
    (hj : 2*j<Module.finrank ℝ F) (k z : ℝ) :
    ∫ y : F, integrand n j k (z,y) = transverseFactor F j * kernel n j k (scale n*z) := by
  let d := Module.finrank ℝ F
  let b := crossRadiusSq (alphaN n k) z
  have hq : ((d-2*j:ℕ):ℝ)/2=qpow n j := by
    have hc : (d:ℝ)+1=(n:ℝ) := by exact_mod_cast hd
    rw [Nat.cast_sub (Nat.le_of_lt hj),Nat.cast_mul,Nat.cast_ofNat]; unfold qpow; linarith
  by_cases hb : 0≤b
  · rw [integrand_height_eq hb,integral_const_mul,radialCut_integral (2*j) _ (sqrt_nonneg _) hj]
    unfold kernel
    rw [scaled_arg_cancel hn]
    by_cases hbp : 0<b
    · rw [ite_eq_left hbp]
      change (scale n*z)^(2*j)*((d:ℝ)*volume.real (ball (0:F) 1)*
          ((sqrt b)^(d-2*j)/((d:ℝ)-(2*j:ℕ)))) = _
      rw [sqrt_natpow_eq hbp,hq]
      unfold transverseFactor; push_cast; dsimp [d,b]; ring
    · have hzero : b=0 := by linarith
      rw [ite_eq_right hbp]
      change _*( _ * ((sqrt b)^(d-2*j)/_)) = _
      rw [hzero,sqrt_zero,zero_pow (by omega : d-2*j≠0)]
      simp
  · rw [integrand_height_zero (lt_of_not_ge hb),integral_zero']
    unfold kernel
    rw [scaled_arg_cancel hn,ite_eq_right (le_of_not_ge hb).not_gt,mul_zero]

theorem integrand_integrable {n j : ℕ} (hn : 16≤n) (hd : Module.finrank ℝ F+1=n)
    (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1) :
    Integrable (integrand (F:=F) n j k) volume := by
  have hdim : 2*j<Module.finrank ℝ F := by omega
  have hp : 0<scale n := sqrt_pos.2 (sqrt_pos.2 (Nat.cast_pos.2 (by omega)))
  have hki : Integrable (kernel n j k) := (majorant_integrable j).mono' (kernel_measurable n j k).aestronglyMeasurable
    (ae_of_all _ (kernel_majorized hn hj hk))
  apply (integrable_prod_iff (integrand_ae n j k)).2
  refine ⟨ae_of_all _ (height_integrable hdim k), ?_⟩
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (integrand_nn n j k _),height_integral (by omega : 0<n) hd hdim]
  exact (hki.comp_mul_left' hp.ne').const_mul _

theorem unnormalized_slope_moment {n j : ℕ} (hn : 16≤n) (hd : Module.finrank ℝ F+1=n)
    (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1) :
    ∫ p in physicalBody F (alphaN n k), (scaledSlope n p)^(2*j) =
       transverseFactor F j / scale n * (∫ u, kernel n j k u) := by
  have hdim : 2*j<Module.finrank ℝ F := by omega
  have hp : 0<scale n := sqrt_pos.2 (sqrt_pos.2 (Nat.cast_pos.2 (by omega)))
  have hInt := integrand_integrable hn hd hj hk
  rw [←integral_indicator (phys_meas _)]
  change (∫ p : ℝ × F, integrand n j k p ∂(volume.prod volume)) = _
  rw [integral_prod _ hInt]
  simp_rw [height_integral (by omega : 0<n) hd hdim]
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hp),smul_eq_mul]
  ring

theorem physicalVolume {n : ℕ} (hn : 16≤n) (hd : Module.finrank ℝ F+1=n) {k : ℝ} (hk : k∈Icc 0 1) :
    volume.real (physicalBody F (alphaN n k)) = volume.real (ball (0:F) 1)/scale n*(∫ u, kernel n 0 k u) := by
  have h := unnormalized_slope_moment (j:=0) hn hd (by decide) hk
  have hdpos : 0 < (Module.finrank ℝ F:ℝ) := by exact_mod_cast (show 0<Module.finrank ℝ F by omega)
  simpa [transverseFactor,ne_of_gt hdpos,integral_const,measureReal_restrict_apply_univ] using h

#print axioms sampleSlope_mean_zero
#print axioms integrand_integrable
#print axioms unnormalized_slope_moment
end
end KiwiLean.S0006.Quartic
