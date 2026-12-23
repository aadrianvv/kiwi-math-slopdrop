import KiwiLean.S0012.ChoiceFlow
import KiwiLean.S0012.PopulationLimit
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Limit-uniform flow is genuinely the generation-count limit. Its tree
measure is built from the same independent child-choice construction, and
on the population-limit event the cone masses have both the customary
martingale formula and the literal limit of level proportions. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def childMass (W : Tree→ℝ) (T : Tree) (i : ℕ) : ℝ :=
  if i<T [] then max 0 (W (below T [i])) else 0

def childTotal (W : Tree→ℝ) (T : Tree) : ℝ := ∑ i∈Finset.range (T []), childMass W T i

def weightLaw (W : Tree→ℝ) (T : Tree) : PMF ℕ := by
  classical
  by_cases h : 0<childTotal W T
  · apply PMF.ofFinset (fun i => ENNReal.ofReal (childMass W T i/childTotal W T)) (Finset.range (T []))
    · rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi => div_nonneg (by simp [childMass,(Finset.mem_range.mp hi)]) h.le),
        ← Finset.sum_div,show (∑ i∈Finset.range (T []),childMass W T i)=childTotal W T from rfl,div_self h.ne',ENNReal.ofReal_one]
    · intro i hi; simp [childMass,show ¬i<T [] from fun hh => hi (Finset.mem_range.mpr hh)]
  · exact PMF.pure 0

def limitUniform (m : ℝ) (T : Tree) : Measure BoundaryRay :=
  choiceFlow (fun v => (weightLaw (popLimit m) (below T v)).toMeasure)

instance (m : ℝ) (T : Tree) : IsProbabilityMeasure (limitUniform m T) := by unfold limitUniform; infer_instance

theorem weightLaw_split {W : Tree→ℝ} {T : Tree} {i : ℕ} (ht : 0<childTotal W T) (hi : i<T []) (hW : 0≤W (below T [i])) :
    weightLaw W T i = ENNReal.ofReal (W (below T [i])/childTotal W T) := by simp [weightLaw,ht,childMass,hi,hW]

def GoodPopulation (m : ℝ) (T : Tree) :=
  ∀ v, 0<popLimit m (below T v) ∧
    popLimit m (below T v)=(∑ i∈Finset.range (T v),popLimit m (below T (v++[i])))/m

theorem total_eq_of_good {m : ℝ} (hm : 0<m) {T : Tree} (h : GoodPopulation m T) (v : Address) :
    childTotal (popLimit m) (below T v)=m*popLimit m (below T v) := by
  have he := (h v).2
  rw [eq_div_iff hm.ne'] at he
  unfold childTotal
  have hh (i : ℕ) (hi : i∈Finset.range (T v)) : childMass (popLimit m) (below T v) i=popLimit m (below T (v++[i])) := by
    have hb : (below T v) []=T v := by simp [below]
    simp [childMass,hb,Finset.mem_range.mp hi,(h (v++[i])).1.le]
  calc
    _ = ∑ i∈Finset.range (T v),popLimit m (below T (v++[i])) := by
      simp only [show (below T v) []=T v from by simp [below]]; exact Finset.sum_congr rfl hh
    _ = _ := he.symm.trans (mul_comm _ _)

theorem limitUniform_cone {m : ℝ} (hm : 0<m) {T : Tree} (h : GoodPopulation m T) (v : Address) (hL : Legal T v) :
    limitUniform m T (addressCone v)=ENNReal.ofReal (popLimit m (below T v)/(m^v.length*popLimit m T)) := by
  have hroot : 0<popLimit m T := by simpa using (h []).1
  induction v using List.reverseRecOn with
  | nil => simp [limitUniform,hroot.ne']
  | append_singleton v i ih =>
    obtain ⟨hl,hi⟩ := (legal_append T v [i]).mp hL
    have hv := (h v).1
    have hw := (h (v++[i])).1
    have ht := total_eq_of_good hm h v
    change choiceFlow _ (addressCone (v++[i]))=_
    rw [choiceFlow_cone_append,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    change limitUniform m T (addressCone v)*weightLaw (popLimit m) (below T v) i=_
    rw [ih hl,weightLaw_split (ht ▸ mul_pos hm hv) hi.1 (by simpa using hw.le),ht,below_below,
      ← ENNReal.ofReal_mul (div_nonneg hv.le (mul_nonneg (pow_nonneg hm.le _) hroot.le))]
    congr 1; simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,pow_succ]
    field_simp [hm.ne',hroot.ne',hv.ne']

theorem descendant_generation_proportion {m : ℝ} (hm : 0<m) {T : Tree} (v : Address)
    (hr : Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T)))
    (hc : Tendsto (fun n => population m n (below T v)) atTop (𝓝 (popLimit m (below T v))))
    (hroot : 0<popLimit m T) :
    Tendsto (fun n => (generation (below T v) n:ℝ)/(generation T (n+v.length):ℝ)) atTop
      (𝓝 (popLimit m (below T v)/(m^v.length*popLimit m T))) := by
  have ht := hc.div ((tendsto_const_nhds (x:=m^v.length)).mul (hr.comp (tendsto_add_atTop_nat v.length))) (mul_pos (pow_pos hm v.length) hroot).ne'
  convert ht using 1
  funext n
  simp only [Function.comp_apply,population,pow_add]
  field_simp [hm.ne']
  exact (div_div_div_cancel_right₀ (pow_ne_zero n hm.ne') _ _).symm

#print axioms limitUniform_cone
#print axioms descendant_generation_proportion
end
end KiwiLean.S0012
