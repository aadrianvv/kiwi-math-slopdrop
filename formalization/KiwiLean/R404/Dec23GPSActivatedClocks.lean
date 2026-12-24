import KiwiLean.R404.Dec23GPSCadlagMarks

/-! Conditional finite activation law of the *same* uniform-mark process.
Given these sites are all white at time zero, their positive-time openings
are independent exponential clocks: the every-pattern mass is proved
without conditioning on a probability-zero infinite color assignment. -/
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSMarks

def half : Bias := ⟨1/2, by norm_num⟩

theorem biasAt_zero (r : ℝ) (hr : 0 ≤ r) : biasAt r hr 0 = half := by
  apply Subtype.ext; norm_num [biasAt,rawBias,half]

def whiteScatter (r : ℝ) (hr : 0 ≤ r) (t : ℝ) (S : Finset Site) (b : Site → Bool) : Set Marks :=
  {m | ∀ z ∈ S, configuration half m z = false ∧ process r hr m t z = b z}

theorem finite_white_scatter {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (S : Finset Site) (b : Site → Bool) :
    markLaw.real (whiteScatter r hr t S b) =
    (1/2 : ℝ)^S.card * ∏ z ∈ S,
      (if b z then 1-Real.exp (-(r*t)) else Real.exp (-(r*t))) := by
  let p := biasAt r hr t
  let interval (z : Site) : Set Bias := if b z then Ioc half p else Ioi p
  have hb : half ≤ p := by
    rw [← biasAt_zero r hr]
    exact monotone_rawBias hr ht
  have E : whiteScatter r hr t S b = (S : Set Site).pi interval := by
    ext m
    apply forall₂_congr
    intro z _
    change (threshold half (m z) = false ∧ threshold p (m z) = b z) ↔ m z ∈ interval z
    cases e : b z with
    | true => simp [threshold,interval,e]
    | false =>
      simp [threshold,interval,e,not_le]
      exact fun h => hb.trans_lt h
  have meas (z : Site) : MeasurableSet (interval z) := by
    cases e : b z <;> simp [interval,e]
  have pv : (p:ℝ) = 1-Real.exp (-(r*t))/2 := by simp only [p,biasAt,rawBias,ite_eq_right (not_lt_of_ge ht)]
  have cell (z : Site) : (volume : Measure Bias).real (interval z) =
      (1/2 : ℝ)*(if b z then 1-Real.exp (-(r*t)) else Real.exp (-(r*t))) := by
    cases e : b z with
    | true =>
      rw [show interval z = Ioc half p by simp [interval,e],measureReal_def,unitInterval.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (show (half:ℝ) ≤ p from hb))]
      simp [half,pv]
      ring
    | false =>
      rw [show interval z = Ioi p by simp [interval,e],measureReal_def,unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
      simp [pv]
      ring
  rw [E,measureReal_def]
  change ((Measure.infinitePi fun _ : Site => (volume : Measure Bias)) ((S : Set Site).pi interval)).toReal = _
  rw [Measure.infinitePi_pi _ (fun z _ => meas z), ENNReal.toReal_prod]
  change (∏ z ∈ S, (volume : Measure Bias).real (interval z)) = _
  simp_rw [cell]
  rw [Finset.prod_mul_distrib,Finset.prod_const]

#print axioms finite_white_scatter
end KiwiLean.R404.Triangular.GPSMarks
