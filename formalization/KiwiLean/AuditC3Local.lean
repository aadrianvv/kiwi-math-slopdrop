module

public import KiwiLean.AuditC3GroupProbability
public import KiwiLean.AuditC3Stars

@[expose] public section
namespace KiwiLean.AuditC3
open Finset MeasureTheory
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total degrees at all non-leaf neighbors of a given center. -/
noncomputable def neighborDegrees (v : V) : List ℕ := ((coreNeighbors G v).toList.map (fun u => G.degree u))

private theorem failProduct_cont (es : List ℕ) : Continuous (failProduct es) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
    exact (continuous_const.sub (continuous_id.pow e)).mul ih

private theorem bernoulliProb_cont {A : Type*} [Fintype A] (E : (A → Bool) → Prop) :
    Continuous (fun x : ℝ => bernoulliProb x E) := by
  unfold bernoulliProb bernoulliAvg
  apply continuous_finsetSum
  intro b _
  apply Continuous.mul _ continuous_const
  unfold bernoulliWeight
  apply continuous_finsetProd
  intro i _
  split <;> fun_prop

theorem actualGroup_le_groupValue (v : V) :
    groupMass G (chosenProbability G) v ≤
      groupValue (G.degree v) (leafNeighbors G v).card (neighborDegrees G v) := by
  let l := (leafNeighbors G v).card
  let d := G.degree v
  let es := neighborDegrees G v
  let A := fun x : ℝ => (1-x)^l * failProduct es x
  let B := fun x : ℝ => x^d * failProduct (es.map (· - 1)) x
  have hA : Continuous A := ((continuous_const.sub continuous_id).pow l).mul (failProduct_cont es)
  have hB : Continuous B := (continuous_id.pow d).mul (failProduct_cont _)
  have hB' : Continuous (fun x => if l = 0 then B x else 0) := by
    split <;> first | exact hB | exact continuous_const
  have hpt (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
      bernoulliProb x (chosenByFlags G v) ≤ 1 - A x + (if l=0 then B x else 0) := by
    have h := chosenByFlags_prob_le G v hx.1 hx.2
    rw [Finset.prod_coe_sort (coreNeighbors G v) (fun u : V => 1-x^G.degree u),
      Finset.prod_coe_sort (coreNeighbors G v) (fun u : V => 1-x^(G.degree u-1))] at h
    simpa only [A,B,d,l,es,neighborDegrees,failProduct,List.map_map,
      Finset.prod_map_toList, Function.comp_def] using h
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) (by norm_num)
    ((bernoulliProb_cont _).intervalIntegrable _ _)
    (((continuous_const.sub hA).add hB').intervalIntegrable _ _) hpt
  change (∫ x in (0:ℝ)..1, bernoulliProb x (chosenByFlags G v)) ≤
    (∫ x in (0:ℝ)..1, (1-A x) + (if l=0 then B x else 0)) at hi
  rw [intervalIntegral.integral_add (f := fun x => 1 - A x) (g := fun x => if l=0 then B x else 0) (continuous_const.sub hA |>.intervalIntegrable _ _)
        (hB'.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := A) intervalIntegrable_const (hA.intervalIntegrable _ _),
    intervalIntegral.integral_const] at hi
  rw [groupMass,chosenProbability_eq_bernoulli]
  change _ ≤ (l:ℝ)/2 + 1 - (∫ x in (0:ℝ)..1, A x) + (if l=0 then (∫ x in (0:ℝ)..1, B x) else 0)
  change (∫ x in (0:ℝ)..1, bernoulliProb x (chosenByFlags G v)) + (l:ℝ)/2 ≤ _
  by_cases hl : l=0 <;> simp [hl] at hi ⊢ <;> linarith

#print axioms actualGroup_le_groupValue
end KiwiLean.AuditC3
