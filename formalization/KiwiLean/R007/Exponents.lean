import KiwiLean.R007.CuspPersistence

/-! # The graphicality and comparison exponents

For continuous centered Gaussian processes with covariance
`(1 + |t-s|/2) * exp (-|t-s|/2)`, the infimum of the finite-interval
logarithmic costs per unit time is the same positive number θ. For
uniform partitions of n the comparison exponent equals θ. For uniform
partitions of 2n the graphicality exponent equals θ/2.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Set MeasureTheory ProbabilityTheory Filter Real Gaussian
open scoped ENNReal NNReal Classical Topology

theorem graphical_normalization {a : ℝ}
    (h : Tendsto (fun n : ℕ => -log (graphicalProbability (2*n)).toReal / log (↑(2*n:ℕ):ℝ))
      atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => -log (graphicalProbability (2*n)).toReal / log (n:ℝ))
      atTop (𝓝 a) := by
  have hh : Tendsto (fun n : ℕ => log (↑(2*n:ℕ):ℝ) / log (n:ℝ)) atTop (𝓝 1) := by
    have hc := (tendsto_const_nhds (x:=log 2)).div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have hu := hc.add (tendsto_const_nhds (x:=(1:ℝ)))
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hp : (1:ℝ) < n := by exact_mod_cast hn
    push_cast
    rw [log_mul (by norm_num) (by positivity),add_div,div_self (log_pos hp).ne']
    rfl
  have ht := h.mul hh
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hp : (1:ℝ) < ↑(2*n:ℕ) := by exact_mod_cast (show 1 < 2*n by omega)
  rw [←mul_div_assoc,div_mul_cancel₀ _ (log_pos hp).ne']

/-- The infimum uses the event on the entire closed time interval. -/
def persistenceRate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (G : ℝ → Ω → ℝ) :=
  sInf ((fun t => -log (survival P G t)/t) '' Ioi 0)

theorem exponents :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ G : ℝ → Ω → ℝ, CuspProcess P G) ∧
    ∃ θ D : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : ℝ → Ω → ℝ},
        CuspProcess P G →
          (∀ t, 0 < survival P G t) ∧
          θ = persistenceRate P G ∧
          Tendsto (fun t => -log (survival P G t)/t) atTop (𝓝 θ) ∧
          Tendsto (fun t => exp (θ*t)*survival P G t) atTop (𝓝 D)) ∧
      Tendsto (fun n : ℕ => -log (graphicalProbability (2*n)).toReal / log (n:ℝ))
        atTop (𝓝 (θ/2)) ∧
      Tendsto (fun n : ℕ => -log (comparableProbability n).toReal / log (n:ℝ)) atTop (𝓝 θ) ∧
      Tendsto (fun n : ℕ => -log (conjugateProbability n).toReal / log (n:ℝ)) atTop (𝓝 (θ/2)) ∧
      Tendsto (fun n : ℕ => -log (orderedProbability n).toReal / log (n:ℝ)) atTop (𝓝 θ) := by
  obtain ⟨θ,D,hθ,hb,hD,hp,hc,hg,ho,hr⟩ := dominance_exponent
  refine ⟨cusp_exists,θ,D,hθ,hb,hD,?_,graphical_normalization hg,hr,hc,ho⟩
  intro Ω _ P G hG
  obtain ⟨ht,hs,hi⟩ := hG.persistence hD hp
  refine ⟨hs,?_,log_rate_of_positive_prefactor hD ht,ht⟩
  exact (hi.csInf_eq ((Set.nonempty_Ioi : (Ioi (0:ℝ)).Nonempty).image _)).symm

#print axioms exponents
end KiwiLean.R007
