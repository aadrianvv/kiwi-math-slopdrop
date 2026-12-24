import KiwiLean.R404.Dec23GPSConditionalMarks
import KiwiLean.R404.Dec23GPSAnnealedPivotal
import Mathlib.MeasureTheory.Integral.Prod

/-! Literal annealed Laplace law under the original infinite product of
uniform spatial marks. Any nonlocal measurable critical pivotal filter
may be used; only actual newly opened initially white sites contribute. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks

def whiteWeight (f : Config → Site → ℝ) (w : Config) (i : Site) := if w i then 0 else f w i
def pairTest (S : Finset Site) (f : Config → Site → ℝ) (v : Site → Bool × Bool) :=
  Real.exp (-(∑ i ∈ S, if (v i).2 && !(v i).1 then f (fun j => (v j).1) i else 0))
def actualLaplace (S : Finset Site) (f : Config → Site → ℝ) (r t : ℝ) (hr : 0 ≤ r) :=
  ∫ m, pairTest S f (fun i => (configuration half m i,process r hr m t i)) ∂markLaw

theorem measurable_pairTest (S : Finset Site) {f : Config → Site → ℝ} (mf : ∀ i, Measurable (fun w => f w i)) :
    Measurable (pairTest S f) := by
  let crit (v : Site → Bool × Bool) := fun j => (v j).1
  have C : Measurable crit := Measurable.of_eval (fun j => measurable_fst.comp (measurable_pi_apply j))
  apply Measurable.exp ∘ Measurable.neg
  apply Finset.measurable_fun_sum
  intro i _
  exact (((mf i).comp C).ite ((measurableSet_singleton true).preimage
    ((measurable_of_countable (fun p : Bool × Bool => p.2 && !p.1)).comp (measurable_pi_apply i))) measurable_const)

theorem actual_laplace_eq {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (S : Finset Site) (f : Config → Site → ℝ)
    (mf : ∀ i, Measurable (fun w => f w i)) (hf : ∀ w i, i ∈ S → 0 ≤ f w i) :
    actualLaplace S f r t hr =
      ∫ w, GPSPoisson.markedLaplace S (activatedBias r t hr ht) (whiteWeight f w) ∂siteLaw half := by
  let q := activatedBias r t hr ht
  let U (m : Marks) := fun i => (configuration half m i,process r hr m t i)
  have mU : Measurable U := Measurable.of_eval fun i =>
    ((measurable_threshold half).comp (measurable_pi_apply i)).prodMk
      ((measurable_threshold _).comp (measurable_pi_apply i))
  have mN : Measurable nextField := Measurable.of_eval fun i => (measurable_of_countable bitStep).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have mT := measurable_pairTest S mf
  let P := (siteLaw half).prod (siteLaw q)
  have mass (v : Site → Bool × Bool) : ‖pairTest S f v‖ ≤ 1 := by
    rw [pairTest,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun i hi => by split <;> first | exact hf _ _ hi | exact le_rfl))
  have integ : Integrable (fun w => pairTest S f (nextField w)) P :=
    (integrable_const 1).mono' ((mT.comp mN).aestronglyMeasurable) (Eventually.of_forall (fun w => mass _))
  change (∫ m, pairTest S f (U m) ∂markLaw) = _
  rw [← integral_map mU.aemeasurable mT.aestronglyMeasurable,physical_joint_critical_step hr ht,
    integral_map mN.aemeasurable mT.aestronglyMeasurable]
  rw [integral_prod _ integ]
  apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
  let L (b : S → Bool) := Real.exp (-(∑ i : S, if b i then whiteWeight f w i else 0))
  have E (b : Config) : pairTest S f (nextField (w,b)) = L (S.restrict b) := by
    unfold pairTest L
    congr 2
    rw [← Finset.sum_attach S]
    apply Finset.sum_congr rfl
    intro i _
    cases h : w i <;> cases k : b i <;> simp [nextField,bitStep,whiteWeight,h,k,Finset.restrict]
  simp_rw [E]
  exact integral_restrict_infinitePi (fun _ : Site => bern q) (s:=S) (f:=L)
    ((measurable_of_countable L).aestronglyMeasurable)

#print axioms actual_laplace_eq
end KiwiLean.R404.Triangular.GPSMarks
