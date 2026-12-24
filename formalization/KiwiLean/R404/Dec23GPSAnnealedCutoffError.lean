import KiwiLean.R404.Dec23GPSPhysicalCutoffError
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrated pivotal-exposure bound on the ORIGINAL physical process.
All permitted importance masks can depend measurably on the whole
initial critical coloring. The price for an omitted potential pivotal
includes its physical activation probability exactly once, with no
independence claim about the pivotal geometry and the initial coloring. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSCutoff
variable {d : Set (GPSQuad.Quad Plane)}
def keepBits (F : Finset Site) (keep : Config → Set Site) (w : Config) (i : F) : Bool :=
  @decide (i.val∈keep w) (Classical.propDecidable _)
theorem measurable_keepBits (F : Finset Site) (keep : Config → Set Site) (hk : ∀ i, MeasurableSet {w | i∈keep w}) :
    Measurable (keepBits F keep) := by
  refine Measurable.of_eval (fun i => measurable_to_bool ?_)
  have eq : (fun w : Config => keepBits F keep w i) ⁻¹' {true} = {w | i.val ∈ keep w} := by
    ext w;simp [keepBits]
  exact eq ▸ hk i.val
theorem kept_exact (F : Finset Site) (keep : Config → Set Site) (w : Config) :
    {i : F | keepBits F keep w i=true}=((↑) ⁻¹' keep w) := by ext i;simp [keepBits]

theorem candidate_measurable {R : ℝ} (rp : 0<R) (S : Finset d) (keep : Config → Set Site)
    (hk : ∀ i, MeasurableSet {w | i∈keep w}) (q : Bias) : MeasurableSet {v | candidate rp S keep q v} := by
  let F := aroundAll rp S
  let params (v : Config × Marks) := (F.restrict v.1,keepBits F keep v.1,F.restrict (configuration q v.2))
  let C : Set ((F → Bool) × (F → Bool) × (F → Bool)) :=
    {a | discrepancy (jointMask rp S) a.1 {i | a.2.1 i=true} a.2.2}
  have m : Measurable params := ((restrict_law F q).measurable.comp measurable_fst).prodMk
    (((measurable_keepBits F keep hk).comp measurable_fst).prodMk
      ((restrict_law F q).measurable.comp ((measurePreserving_configuration q).measurable.comp measurable_snd)))
  have eq : {v | candidate rp S keep q v}=params ⁻¹' C := by
    ext v
    change discrepancy _ _ _ _ ↔ discrepancy _ _ {i | keepBits F keep v.1 i=true} _
    rw [kept_exact]
  rw [eq]
  exact m (Set.to_countable _).measurableSet

theorem risk_measurable {R : ℝ} (rp : 0<R) (S : Finset d) (keep : Config → Set Site)
    (hk : ∀ i, MeasurableSet {w | i∈keep w}) (q : Bias) (i : aroundAll rp S) :
    Measurable (fun w => risk rp S q keep w i) := by
  let F := aroundAll rp S
  let params (w : Config) := (F.restrict w,keepBits F keep w)
  let eval (a : (F→Bool) × (F→Bool)) := (finiteColorLaw q).real {u | a.2 i=false ∧ possible (jointMask rp S) a.1 i u}
  have eq : (fun w => risk rp S q keep w i)=eval ∘ params := by
    funext w
    simp [risk,eval,params,keepBits,F]
  rw [eq]
  exact (measurable_of_countable _).comp ((restrict_law F q).measurable.prodMk (measurable_keepBits F keep hk))

theorem physical_cutoff_bound {R : ℝ} (rp : 0<R) (S : Finset d) {r T : ℝ} (hr : 0≤r) (hT : 0≤T)
    (keep : Config → Set Site) (hk : ∀ i, MeasurableSet {w | i∈keep w}) :
    markLaw.real (physicalDiscrepancy (T:=T) rp S hr keep) ≤
      (activatedBias r T hr hT).val *
        ∑ i, ∫ w, risk rp S (activatedBias r T hr hT) keep w i ∂siteLaw half := by
  let q := activatedBias r T hr hT
  let B := {v | candidate rp S keep q v}
  have mb : MeasurableSet B := candidate_measurable rp S keep hk q
  refine (measureReal_mono (μ:=markLaw) (physical_discrepancy_subset rp S hr hT keep)).trans ?_
  rw [← map_measureReal_apply physical_split_field.measurable mb,physical_split_field.map_eq]
  have F : ((siteLaw half).prod markLaw).real B = ∫ w, markLaw.real (Prod.mk w ⁻¹' B) ∂siteLaw half := by
    rw [measureReal_def,Measure.prod_apply mb]
    exact (integral_toReal (measurable_measure_prodMk_left mb).aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  have intR (i : aroundAll rp S) : Integrable (fun w => risk rp S q keep w i) (siteLaw half) :=
    (integrable_const 1).mono' (risk_measurable rp S keep hk q i).aestronglyMeasurable
      (Eventually.of_forall fun w => (abs_of_nonneg measureReal_nonneg).trans_le (measureReal_le_one (μ:=finiteColorLaw q)))
  have intF : Integrable (fun w => markLaw.real (Prod.mk w ⁻¹' B)) (siteLaw half) :=
    (integrable_const 1).mono' (measurable_measure_prodMk_left mb).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun w => (abs_of_nonneg measureReal_nonneg).trans_le (measureReal_le_one (μ:=markLaw)))
  change ((siteLaw half).prod markLaw).real B ≤ _
  rw [F]
  refine (integral_mono intF ((integrable_finsetSum Finset.univ (fun i _ => intR i)).const_mul q.val)
    (conditional_discrepancy_bound rp S keep q)).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => intR i)]

#print axioms physical_cutoff_bound
end KiwiLean.R404.Triangular.GPSPlane
