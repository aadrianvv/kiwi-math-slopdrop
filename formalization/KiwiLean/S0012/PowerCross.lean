import KiwiLean.S0012.PowerIteration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw

/-! Independent off-diagonal terms in the elementary p-moment recursion.
No integral of the square of a single coordinate is ever requested. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [DecidableEq ι] in
private theorem hLaw (i : ι) : HasLaw (fun x : ι→Ω => x i) μ (Measure.infinitePi (fun _ : ι => μ)) :=
  ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval_infinitePi _ i).map_eq⟩

def crossTerm (A : Finset ι) (g : Ω→ℝ) (i : ι) (x : ι→Ω) : ℝ :=
  ∑ j∈A.erase i,g (x i)*g (x j)

theorem crossTerm_integral (A : Finset ι) {g : Ω→ℝ} (hm : Measurable g) (hg : Integrable g μ)
    (hmean : ∫ z,g z ∂μ=1) (i : ι) :
    Integrable (crossTerm A g i) (Measure.infinitePi (fun _ : ι => μ)) ∧
    (∫ x, crossTerm A g i x ∂Measure.infinitePi (fun _ : ι => μ))= (A.erase i).card := by
  let P := Measure.infinitePi (fun _ : ι => μ)
  let X (j : ι) := fun x : ι→Ω => g (x j)
  have hI (j : ι) : Integrable (X j) P := (hLaw μ j).integrable_comp hg
  have hX (j : ι) : ∫ x, X j x ∂P=1 := ((hLaw μ j).integral_comp hg.aestronglyMeasurable).trans hmean
  have hi (j : ι) (hj : j∈A.erase i) : IndepFun (X i) (X j) P :=
    (iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ => g) (fun _ => hm)).indepFun (Finset.ne_of_mem_erase hj).symm
  have hJ (j : ι) (hj : j∈A.erase i) : Integrable (fun x => X i x*X j x) P := (hi j hj).integrable_mul (hI i) (hI j)
  have hQ (j : ι) (hj : j∈A.erase i) : ∫ x, X i x * X j x ∂P=1 := by
    rw [(hi j hj).integral_fun_mul_eq_mul_integral (hI i).aestronglyMeasurable (hI j).aestronglyMeasurable,hX,hX,one_mul]
  constructor
  · exact integrable_finsetSum _ hJ
  · change (∫ x, ∑ j∈A.erase i, X i x*X j x ∂P)=_
    rw [integral_finsetSum _ hJ,Finset.sum_congr rfl hQ]; simp

theorem affine_sibling_budget (A : Finset ι) {g : Ω→ℝ} (hm : Measurable g) (hg : Integrable g μ)
    (hmean : ∫ z,g z ∂μ=1) {i : ι} (hi : i∈A) :
    let P:=Measure.infinitePi (fun _ : ι => μ)
    let F:=fun x : ι→Ω => g (x i)*(1+(∑ j∈A.erase i,g (x j))/(A.card:ℝ))
    Integrable F P ∧ ∫ x, F x ∂P ≤ 2 := by
  let P:=Measure.infinitePi (fun _ : ι => μ)
  have he (x : ι→Ω) : g (x i)*(1+(∑ j∈A.erase i,g (x j))/(A.card:ℝ))=g (x i)+crossTerm A g i x/(A.card:ℝ) := by
    simp only [crossTerm,mul_add,mul_one,mul_div_assoc',Finset.mul_sum]
  have hC := crossTerm_integral μ A hm hg hmean i
  have hI : Integrable (fun x : ι→Ω=>g (x i)) P := (hLaw μ i).integrable_comp hg
  have heI : ∫ x : ι→Ω,g (x i) ∂P=1 := ((hLaw μ i).integral_comp hg.aestronglyMeasurable).trans hmean
  dsimp only
  simp_rw [he]
  constructor
  · exact hI.add (hC.1.div_const _)
  · rw [integral_add hI (hC.1.div_const _),integral_div,heI,hC.2]
    have hb : (A.erase i).card≤A.card := Finset.card_le_card (Finset.erase_subset _ _)
    have hp : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    have hh : ((A.erase i).card:ℝ)/(A.card:ℝ)≤1 := (div_le_one hp).mpr (by exact_mod_cast hb)
    linarith

#print axioms crossTerm_integral
#print axioms affine_sibling_budget
end
end KiwiLean.S0012
