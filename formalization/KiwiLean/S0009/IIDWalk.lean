import KiwiLean.S0009.IntegralTest

/-! Transport of the test to increments on any probability space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℤ}

omit [IsProbabilityMeasure P] in
lemma simple_map (me : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (step : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1)
    (fair : ∀ i, P.real {ω | X i ω = 1} = 1/2) :
    Simple (P.map (fun ω i => X i ω)) := by
  let F : Ω → Path := fun ω i => X i ω
  have H : Measurable F := Measurable.of_eval me
  constructor
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hs
    have E (i : ℕ) (h : i ∈ S) : MeasurableSet (coordinate i ⁻¹' sets i) :=
      (hs i h).preimage (coordinate_meas i)
    rw [Measure.map_apply H (S.measurableSet_biInter E)]
    simp only [preimage_iInter]
    apply (ind.measure_inter_preimage_eq_mul S hs).trans
    apply Finset.prod_congr rfl
    intro i h
    rw [Measure.map_apply H (E i h)]
    rfl
  · intro i
    have G : MeasurableSet {w : Path | w i = 1 ∨ w i = -1} :=
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    exact (ae_map_iff H.aemeasurable G).mpr (step i)
  intro i
  have G : MeasurableSet {w : Path | w i = 1} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [measureReal_def,Measure.map_apply H G]
  exact fair i

theorem iid_favourite_site_test (me : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (step : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1)
    (fair : ∀ i, P.real {ω | X i ω = 1} = 1/2)
    {a : ℕ → ℝ} (h : MonotoneOn a (Ici 1)) (p : ∀ i ≥ 1, 0 < a i) :
    (Summable (term a) → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ z, Favourite (fun i => X i ω) n z → (z:ℝ) < a n * √n) ∧
    (¬ Summable (term a) → ∀ᵐ ω ∂P, ∃ᶠ n in atTop,
      ∀ z, Favourite (fun i => X i ω) n z → a n * √n < z) := by
  have H : Measurable (fun ω i => X i ω) := Measurable.of_eval me
  let inst : IsProbabilityMeasure (P.map (fun ω i => X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff H.aemeasurable).mpr inferInstance
  have Q := shi_toth_integral_test (simple_map me ind step fair) h p
  exact ⟨fun q => ae_of_ae_map H.aemeasurable (Q.1 q),
    fun q => ae_of_ae_map H.aemeasurable (Q.2 q)⟩

#print axioms iid_favourite_site_test

end KiwiLean.S0009
