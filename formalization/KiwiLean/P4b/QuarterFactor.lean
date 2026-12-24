import KiwiLean.P4b.QuarterLaws
import KiwiLean.P4b.QuarterArea
import KiwiLean.P4b.QuarterTest
import KiwiLean.P4b.QuarterAssembly

/-! Exact two-sided contact probabilities and independent prepending.
All assertions are for the unconditioned Brownian law. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real Quarter
open scoped unitInterval
noncomputable section

variable (F : FBM (1/2)) {a b T : ℝ} {A : (ℝ → ℝ) → Prop}

theorem test_product (hT : 0 < T) (ha : T ≤ a) (hb : a ≤ b) (h : FiniteTest T A) :
    F.μ.real {ω | A (back (fun s ↦ F.B s ω) (F.area ω) a) ∧
      A (forth (fun s ↦ F.B s ω) (F.area ω) b)} = (F.μ.real {ω | A (F.area ω)})^2 := by
  have he := F.independent_blocks hT.le ha hb h.closed.measurableSet h.closed.measurableSet
  rw [h.event (F.past a T) (fun ω ↦ back (fun s ↦ F.B s ω) (F.area ω) a)
      (fun _ ↦ F.areaCLM_past hT),
    h.event (F.future b T) (fun ω ↦ forth (fun s ↦ F.B s ω) (F.area ω) b)
      (fun _ ↦ F.areaCLM_future hT),
    h.event (F.block T) F.area (fun _ ↦ F.areaCLM_block hT),← sq] at he
  exact he

theorem factorizes : Factorizes (fun ω t ↦ F.B t ω) F.area F.μ := by
  constructor
  · intro N k hN hk
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact F.test_product (by positivity) (mem_sites hk).1 le_rfl (integer_test N)
  · intro N hN
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact F.test_product (T := 3*N) (a := 3*N) (b := 3*N)
      (by positivity) le_rfl le_rfl (interval_test hp.le (fun t ↦ -(2*√N)*t))
  intro N k hN hk M _
  have hp : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact F.test_product (T := N) (a := k-1) (b := k+2)
    (by linarith) (by linarith [(mem_sites hk).1]) (by linarith)
    (interval_test le_rfl (fun t ↦ (4*M)*(1+t)))

private theorem prepend_product (ha : 0 < a) (hT : 0 < T) (h : FiniteTest T A) :
    F.μ.real {ω | F.B a ω ≤ -4*√a ∧ F.area ω a ≤ -4*a*√a ∧
      A (forth (fun s ↦ F.B s ω) (F.area ω) a)} =
      F.μ.real {ω | F.B a ω ≤ -4*√a ∧ F.area ω a ≤ -4*a*√a} *
        F.μ.real {ω | A (F.area ω)} := by
  let S := {g : C(I, ℝ) | g (rescale a a) ≤ -4*√a ∧ areaCLM a a g ≤ -4*a*√a}
  have hs : MeasurableSet S := (measurableSet_le (ContinuousMap.measurable_eval _)
    measurable_const).inter (measurableSet_le (areaCLM a a).measurable measurable_const)
  have he := F.independent_initial ha.le hT.le hs h.closed.measurableSet
  have hm : F.block a ⁻¹' S = {ω | F.B a ω ≤ -4*√a ∧ F.area ω a ≤ -4*a*√a} := by
    ext ω
    simp only [S,mem_preimage,mem_ofPred,F.areaCLM_block ha ha.le le_rfl,
      F.block_rescale ha ha.le le_rfl]
  rw [hm,h.event (F.future a T) (fun ω ↦ forth (fun s ↦ F.B s ω) (F.area ω) a)
      (fun _ ↦ F.areaCLM_future hT),
    h.event (F.block T) F.area (fun _ ↦ F.areaCLM_block hT)] at he
  simp only [ofPred_and,inter_assoc] at he ⊢
  exact he

theorem prepends {α : ℝ} (ha : ∀ r : ℝ, 0 < r →
    α ≤ F.μ.real {ω | F.B r ω ≤ -4*√r ∧ F.area ω r ≤ -4*r*√r}) :
    Prepends (fun ω t ↦ F.B t ω) F.area F.μ α := by
  intro r u T hr hu huT f _
  by_cases ht : 0 < T
  · rw [F.prepend_product hr ht (interval_test hu f)]
    exact mul_le_mul_of_nonneg_right (ha _ hr) measureReal_nonneg
  have hz : T = 0 := by linarith
  have hu' : u = 0 := by linarith
  subst T u
  by_cases hf : 0 ≤ f 0
  · simpa [forth,hf] using ha r hr
  simp [forth,hf]

#print axioms factorizes
#print axioms prepends
end
end KiwiLean.P4b.FBM
