import KiwiLean.S0003.ExteriorKernelIntegral

/-! Critical exterior exponent d: on a bounded ball each dyadic shell
costs the same constant. This is the logarithmic Green convolution regime
in dimension four. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def boundedExterior (x : X) (R : ℝ) (J : ℕ) :=
  {z | R ≤ dist z x ∧ dist z x ≤ R*(2:ℝ)^(J+1)}

def shellPrefix (x : X) (R : ℝ) (J : ℕ) : Set X := ⋃ j < J+1, exteriorAnnulus x R j

omit [MeasurableSpace X] [BorelSpace X] in
theorem boundedExterior_subset (x : X) (R : ℝ) (_hR : 0 < R) (J : ℕ) :
    boundedExterior x R J ⊆ shellPrefix x R J := by
  intro z hz
  let P := fun j : ℕ => dist z x ≤ R*(2:ℝ)^(j+1)
  have he : ∃ j, P j := ⟨J,hz.2⟩
  let j := Nat.find he
  have jJ : j ≤ J := Nat.find_min' he hz.2
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨by omega,?_,Nat.find_spec he⟩⟩
  by_cases hj : j=0
  · rw [hj,pow_zero,mul_one];exact hz.1
  have hj' : j-1 < j := by omega
  have hh := Nat.find_min he hj'
  have hj1 : j-1+1=j := by omega
  change ¬dist z x ≤ R*(2:ℝ)^(j-1+1) at hh
  rw [hj1] at hh
  exact le_of_not_ge hh

theorem critical_shell_integral (μ : Measure X) (x : X) (R C : ℝ)
    (hR : 0 < R) (d j : ℕ)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in exteriorAnnulus x R j, ENNReal.ofReal (1/(dist z x)^d) ∂μ ≤ ENNReal.ofReal (C*2^d) := by
  let f : X→ℝ≥0∞ := fun z => ENNReal.ofReal (1/(dist z x)^d)
  have hrad : 0 < R*(2:ℝ)^j := by positivity
  have hrup : 0 < R*(2:ℝ)^(j+1) := by positivity
  have hbound : ∀ z ∈ exteriorAnnulus x R j,
      f z ≤ ENNReal.ofReal (1/(R*(2:ℝ)^j)^d) := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (pow_pos hrad _) (pow_le_pow_left₀ hrad.le hz.1 _))
  have hh : (∫⁻ z in exteriorAnnulus x R j, f z ∂μ) ≤
      ∫⁻ _ in exteriorAnnulus x R j, ENNReal.ofReal (1/(R*(2:ℝ)^j)^d) ∂μ :=
    setLIntegral_mono' (exteriorAnnulus_measurable x R j) hbound
  rw [setLIntegral_const] at hh
  have hmass : μ (exteriorAnnulus x R j) ≤ ENNReal.ofReal (C*(R*(2:ℝ)^(j+1))^d) :=
    (measure_mono (show exteriorAnnulus x R j ⊆ Metric.closedBall x (R*(2:ℝ)^(j+1)) from fun _ hz => hz.2)).trans (growth _ hrup)
  apply hh.trans
  have hscale : (1/(R*(2:ℝ)^j)^d)*(C*(R*(2:ℝ)^(j+1))^d)=C*2^d := by
    rw [pow_succ]
    simp only [mul_pow]
    field_simp [hR.ne']
  rw [←hscale,ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(R*(2:ℝ)^j)^d)]
  exact mul_le_mul_right hmass _

omit [MeasurableSpace X] [BorelSpace X] in
theorem shellPrefix_succ (x : X) (R : ℝ) (J : ℕ) :
    shellPrefix x R (J+1) = shellPrefix x R J ∪ exteriorAnnulus x R (J+1) := by
  ext z
  simp only [shellPrefix,mem_iUnion,mem_union]
  constructor
  · rintro ⟨j,hj,hz⟩
    by_cases h : j < J+1
    · exact Or.inl ⟨j,h,hz⟩
    · have E : j=J+1 := by omega
      exact Or.inr (E ▸ hz)
  · rintro (⟨j,hj,hz⟩ | hz)
    · exact ⟨j,by omega,hz⟩
    · exact ⟨J+1,by omega,hz⟩

theorem critical_bounded_exterior (μ : Measure X) (x : X) (R C : ℝ)
    (hR : 0 < R) (d J : ℕ)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in boundedExterior x R J, ENNReal.ofReal (1/(dist z x)^d) ∂μ ≤
      (J+1:ℝ≥0∞)*ENNReal.ofReal (C*2^d) := by
  let f : X→ℝ≥0∞ := fun z => ENNReal.ofReal (1/(dist z x)^d)
  have HH : ∀ j : ℕ, (∫⁻ z in shellPrefix x R j,f z ∂μ) ≤
      (j+1:ℝ≥0∞)*ENNReal.ofReal (C*2^d) := by
    intro j
    induction j with
    | zero =>
      have E : shellPrefix x R 0=exteriorAnnulus x R 0 := by
        ext z; simp [shellPrefix]
      simpa [f,E] using critical_shell_integral μ x R C hR d 0 growth
    | succ j ih =>
      rw [shellPrefix_succ]
      apply (lintegral_union_le f (shellPrefix x R j) (exteriorAnnulus x R (j+1))).trans
      have H := add_le_add ih (critical_shell_integral μ x R C hR d (j+1) growth)
      simpa [f,add_mul] using H
  exact (lintegral_mono' (Measure.restrict_mono (boundedExterior_subset x R hR J) le_rfl) (show f ≤ f from le_rfl)).trans (HH J)

#print axioms boundedExterior_subset
#print axioms critical_shell_integral
#print axioms critical_bounded_exterior
end
end KiwiLean.S0003
