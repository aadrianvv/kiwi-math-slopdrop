import Mathlib.MeasureTheory.Measure.Prod
/-! Product closure in the **uniform measurable-event distance**, not merely on
product events. An actual conditioned law which is ε-close to a product of
proxy laws is 3ε-close to the product of its *own real marginals*, including
on arbitrarily moving joint events. All statements use unnormalized errors,
so no inaccessible equality of endpoint state distributions is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
def allEventLe {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z) (e : ℝ≥0∞) : Prop :=
  ∀ s : Set Z, MeasurableSet s → μ s ≤ ν s+e

private theorem allEventLe_trans {μ ν ρ : Measure X} {a b : ℝ≥0∞}
    (l : allEventLe μ ν a) (r : allEventLe ν ρ b) : allEventLe μ ρ (b+a) := by
  intro s ms
  exact (l s ms).trans ((add_le_add (r s ms) le_rfl).trans_eq (add_assoc _ _ _))

theorem allEventLe_prod {μ μ' : Measure X} {ν ν' : Measure Y} {a b : ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hx : allEventLe μ μ' a) (hy : allEventLe ν ν' b) : allEventLe (μ.prod ν) (μ'.prod ν') (a+b) := by
  apply allEventLe_trans (ν:=μ.prod ν')
  · intro s ms
    rw [Measure.prod_apply ms, Measure.prod_apply ms]
    calc
      _ ≤ ∫⁻x,ν' (Prod.mk x ⁻¹' s)+b ∂μ := lintegral_mono fun x=>hy _ (measurable_prodMk_left ms)
      _ = _ := by rw [lintegral_add_right _ measurable_const];simp
  · intro s ms
    rw [Measure.prod_apply_symm ms, Measure.prod_apply_symm ms]
    calc
      _ ≤ ∫⁻y,μ' ((fun x=> (x,y)) ⁻¹' s)+a ∂ν' := lintegral_mono fun y=>hx _ (measurable_prodMk_right ms)
      _ = _ := by rw [lintegral_add_right _ measurable_const];simp

/-- Two-sided bounds for the actual conditioned pair against its own product law. -/
theorem joint_vs_own_product (J : Measure (X×Y)) (U : Measure X) (V : Measure Y)
    [IsProbabilityMeasure J] [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    {e : ℝ≥0∞} (up : allEventLe J (U.prod V) e) (lo : allEventLe (U.prod V) J e) :
    allEventLe J ((J.map Prod.fst).prod (J.map Prod.snd)) (e+e+e) ∧
    allEventLe ((J.map Prod.fst).prod (J.map Prod.snd)) J (e+e+e) := by
  let L:=J.map Prod.fst
  let R:=J.map Prod.snd
  haveI : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have lx (s : Set X) (m : MeasurableSet s) : L s=J (s×ˢ(univ:Set Y)) := by
    rw [show L=J.map Prod.fst from rfl, Measure.map_apply measurable_fst m,Set.prod_univ]
  have rx (s : Set Y) (m : MeasurableSet s) : R s=J ((univ:Set X)×ˢs) := by
    rw [show R=J.map Prod.snd from rfl, Measure.map_apply measurable_snd m,Set.univ_prod]
  have lU : allEventLe L U e := by
    intro s m;rw [lx s m];simpa only [Measure.prod_prod,measure_univ,mul_one] using up _ (m.prod MeasurableSet.univ)
  have Ul : allEventLe U L e := by
    intro s m;rw [lx s m];simpa only [Measure.prod_prod,measure_univ,mul_one] using lo _ (m.prod MeasurableSet.univ)
  have rV : allEventLe R V e := by
    intro s m;rw [rx s m];simpa only [Measure.prod_prod,measure_univ,one_mul] using up _ (MeasurableSet.univ.prod m)
  have Vr : allEventLe V R e := by
    intro s m;rw [rx s m];simpa only [Measure.prod_prod,measure_univ,one_mul] using lo _ (MeasurableSet.univ.prod m)
  exact ⟨allEventLe_trans up (allEventLe_prod Ul Vr), by simpa only [add_assoc] using allEventLe_trans (allEventLe_prod lU rV) lo⟩
#print axioms allEventLe_prod
#print axioms joint_vs_own_product
end KiwiLean.R007.Gaussian
