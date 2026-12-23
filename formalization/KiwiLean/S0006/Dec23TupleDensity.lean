import KiwiLean.S0006.Dec23TupleRotate

namespace KiwiLean.S0006.Proportional
open scoped ENNReal BigOperators
open Set MeasureTheory MeasureTheory.Measure Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On k-tuples, normalized Lebesgue measure on a body is the product
Lebesgue measure restricted to its k-th Cartesian power, with the kth
power of the one-point normalizing factor. -/
theorem iid_uniformIn_eq (k : ℕ) {T : Set E} (hpos : volume T ≠ 0) (hfin : volume T ≠ ⊤) :
    Measure.pi (fun _ : Fin k => uniformIn T) =
      (volume T)⁻¹^k • (Measure.pi (fun _ : Fin k => (volume : Measure E))).restrict
        (Set.univ.pi (fun _ => T)) := by
  have : IsProbabilityMeasure (uniformIn T) := by
    constructor; simp [uniformIn,ENNReal.inv_mul_cancel hpos hfin]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (.univ_pi hs),
    ← Set.pi_inter_distrib,Measure.pi_pi]
  simp_rw [uniformIn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hs _)]
  rw [Finset.prod_mul_distrib]
  simp

/-- Uniform iid samples from any body between concentric radius-one and
radius-r balls are dominated, on the whole tuple sigma-algebra, by the
iid radius-r ball law times r^(n*k). -/
theorem iid_uniform_compare (k : ℕ) {T : Set E} {r : ℝ} (hr : 0 < r)
    (inner : closedBall (0:E) 1 ⊆ T) (outer : T ⊆ closedBall (0:E) r) :
    Measure.pi (fun _ : Fin k => uniformIn T) ≤
      ((ENNReal.ofReal r) ^ (Module.finrank ℝ E) )^k • Measure.pi (fun _ : Fin k => ballUniform r E) := by
  let B := closedBall (0:E) r
  let a := (ENNReal.ofReal r)^(Module.finrank ℝ E)
  have ha0 : a ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hr)
  have haf : a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hTr : volume T ≠ 0 := ne_of_gt ((ball_mass_pos 1 zero_lt_one).trans_le (measure_mono inner))
  have hTf : volume T ≠ ⊤ := measure_ne_top_of_subset outer (ball_mass_finite r)
  have hB0 : volume B ≠ 0 := (ball_mass_pos r hr).ne'
  have hBf : volume B ≠ ⊤ := ball_mass_finite r
  have hscale : volume B = a*volume (closedBall (0:E) 1) := by
    rw [show B = closedBall (0:E) r from rfl,addHaar_closedBall' _ _ hr.le,ENNReal.ofReal_pow hr.le]
  have hinv : (volume T)⁻¹ ≤ a*(volume B)⁻¹ := by
    rw [hscale,ENNReal.mul_inv (Or.inl ha0) (Or.inl haf),← mul_assoc,ENNReal.mul_inv_cancel ha0 haf,one_mul]
    exact ENNReal.inv_le_inv.mpr (measure_mono inner)
  intro A
  change Measure.pi (fun _ : Fin k => uniformIn T) A ≤
    (a^k • Measure.pi (fun _ : Fin k => uniformIn B)) A
  rw [iid_uniformIn_eq k hTr hTf,iid_uniformIn_eq k hB0 hBf,
    Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul]
  let prodVol := Measure.pi (fun _ : Fin k => (volume : Measure E))
  have hsubset : Set.univ.pi (fun _ : Fin k => T) ⊆ Set.univ.pi (fun _ => B) :=
    Set.pi_mono (fun _ _ => outer)
  have hcmp := Measure.restrict_mono_set prodVol hsubset A
  calc
    _ ≤ (a*(volume B)⁻¹)^k*(prodVol.restrict (Set.univ.pi (fun _ => B))) A :=
      mul_le_mul' (pow_le_pow_left' hinv k) hcmp
    _ = _ := by rw [mul_pow,mul_assoc]

/-- Detection probability under the actual thin nonconvex-body law.
The estimate is useful for all k≤γn by choosing δ small depending on γ. -/
theorem iid_body_nearEvent [Nontrivial E] (k : ℕ) {T : Set E} {r δ : ℝ}
    (hr : 0 < r) (inner : closedBall (0:E) 1 ⊆ T) (outer : T ⊆ closedBall (0:E) r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (e : E) (he : ‖e‖=1) :
    Measure.pi (fun _ : Fin k => uniformIn T) (nearEvent k δ e) ≤
      ENNReal.ofReal (r^(Module.finrank ℝ E*k) *
           ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-k))) := by
  refine (iid_uniform_compare k hr inner outer (nearEvent k δ e)).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ENNReal.ofReal_pow hr.le,pow_mul]
  exact mul_le_mul' le_rfl (iid_nearEvent_ball k r δ hr hδ hδ' e he)

#print axioms iid_body_nearEvent
end KiwiLean.S0006.Proportional
