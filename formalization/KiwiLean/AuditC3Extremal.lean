module

public import KiwiLean.AuditC3Probability
public import KiwiLean.AuditC3Core
public import KiwiLean.AuditC3Chosen
public import KiwiLean.AuditC3Sum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact conditional comparison probabilities for the three-leaf, two-core-neighbor
profile, retaining overlap between the two neighboring closed tests. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset MeasureTheory SimpleGraph

/-- The comparison flags at every required success coordinate. -/
def allSuccess {α : Type*} (A : Finset α) (w : α → Bool) : Prop :=
  ∀ i ∈ A, w i = true

/-- The comparison flags at every required failure coordinate. -/
def allFailure {α : Type*} (L : Finset α) (w : α → Bool) : Prop :=
  ∀ i ∈ L, w i = false

/-- The exact mass of joint success and failure requirements on disjoint coordinates. -/
theorem bernoulliProb_rectangle {α : Type*} [Fintype α] {A L : Finset α}
    (x : ℝ) (hAL : Disjoint A L) :
    bernoulliProb x (fun w => allSuccess A w ∧ allFailure L w) =
      x^A.card*(1-x)^L.card := by
  classical
  let coord (i : α) (b : Bool) := (i ∈ A → b = true) ∧ (i ∈ L → b = false)
  let f (i : α) (b : Bool) := (if b then x else 1-x)*eventValue (coord i b)
  have he (w : α → Bool) : (allSuccess A w ∧ allFailure L w) ↔ ∀ i, coord i (w i) := by
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hprod (w : α → Bool) :
      eventValue (allSuccess A w ∧ allFailure L w) = ∏ i, eventValue (coord i (w i)) := by
    rw [he]
    by_cases h : ∀ i, coord i (w i)
    · simp [eventValue, h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [eventValue, hi])]
      simp [eventValue, h]
  have hrow (i : α) : (∑ b : Bool, f i b) = (if i ∈ A then x else 1)*(if i ∈ L then 1-x else 1) := by
    by_cases hA : i ∈ A
    · have hL := disjoint_left.mp hAL hA
      simp [f, coord, hA, hL, eventValue]
    · by_cases hL : i ∈ L <;> simp [f, coord, hA, hL, eventValue]
  unfold bernoulliProb bernoulliAvg
  calc
    _ = ∑ w : α → Bool, ∏ i, f i (w i) := by
      apply sum_congr rfl
      intro w _
      change bernoulliWeight x w * eventValue (allSuccess A w ∧ allFailure L w) = _
      rw [hprod, bernoulliWeight, ← prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [hrow, prod_mul_distrib, prod_ite_mem_eq, prod_const]

private theorem bernoulliAvg_sub {α : Type*} [Fintype α] (x : ℝ) (f g : (α → Bool) → ℝ) :
    bernoulliAvg x (fun w => f w-g w) = bernoulliAvg x f - bernoulliAvg x g := by
  classical
  simp only [bernoulliAvg, mul_sub, sum_sub_distrib]

private theorem eventValue_three {p q r : Prop} :
    eventValue (¬p ∨ q ∨ r) = 1-eventValue p+eventValue (q ∧ p)+eventValue (r ∧ p)-
      eventValue ((q ∧ r) ∧ p) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    norm_num [eventValue, hp, hq, hr]

private theorem allSuccess_union {α : Type*} [DecidableEq α] (A B : Finset α) (w : α → Bool) :
    allSuccess (A∪B) w ↔ allSuccess A w ∧ allSuccess B w := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (mem_union_left _ hi), fun i hi => h i (mem_union_right _ hi)⟩
  · intro h i hi
    exact (mem_union.mp hi).elim (h.1 i) (h.2 i)

/-- A leaf win suffices, or at least one of the two core-neighbor tests succeeds. -/
def extremalFlags {α : Type*} (A B L : Finset α) (w : α → Bool) : Prop :=
  ¬allFailure L w ∨ allSuccess A w ∨ allSuccess B w

/-- The overlap size is accounted for through the actual union cardinality. -/
noncomputable def extremalKernel (k : ℕ) (x : ℝ) : ℝ :=
  1-(1-x)^3+(1-x)^3*(2*x^5-x^k)

/-- Exact DNF mass, including the shared comparisons between the two size-five tests. -/
theorem bernoulliProb_extremal {α : Type*} [Fintype α] [DecidableEq α] (x : ℝ)
    (A B L : Finset α) (hAL : Disjoint A L) (hBL : Disjoint B L)
    (hA : A.card = 5) (hB : B.card = 5) (hL : L.card = 3) :
    bernoulliProb x (extremalFlags A B L) = extremalKernel (A∪B).card x := by
  classical
  have hup : Disjoint (A∪B) L := by
    rw [disjoint_union_left]
    exact ⟨hAL,hBL⟩
  have hf (w : α → Bool) :
      eventValue (extremalFlags A B L w) =
        1-eventValue (allFailure L w)+eventValue (allSuccess A w ∧ allFailure L w)+
          eventValue (allSuccess B w ∧ allFailure L w)-
          eventValue (allSuccess (A∪B) w ∧ allFailure L w) := by
    rw [extremalFlags, allSuccess_union]
    exact eventValue_three
  have hL' : bernoulliProb x (allFailure L) = (1-x)^3 := by
    simpa [allSuccess, hL] using bernoulliProb_rectangle x (A:=∅) (L:=L) (by simp)
  calc
    _ = bernoulliAvg x (fun w => 1-eventValue (allFailure L w)+
        eventValue (allSuccess A w ∧ allFailure L w)+
        eventValue (allSuccess B w ∧ allFailure L w)-
        eventValue (allSuccess (A∪B) w ∧ allFailure L w)) :=
      congrArg (bernoulliAvg x) (funext hf)
    _ = 1-bernoulliProb x (allFailure L)+
        bernoulliProb x (fun w => allSuccess A w ∧ allFailure L w)+
        bernoulliProb x (fun w => allSuccess B w ∧ allFailure L w)-
        bernoulliProb x (fun w => allSuccess (A∪B) w ∧ allFailure L w) := by
      simp only [bernoulliAvg_sub, bernoulliAvg_add, bernoulliAvg_const, bernoulliProb]
    _ = _ := by
      rw [hL', bernoulliProb_rectangle x hAL, bernoulliProb_rectangle x hBL,
        bernoulliProb_rectangle x hup, hA, hB, hL, extremalKernel]
      ring

/-- The full group contribution corresponding to the exact overlap kernel. -/
noncomputable def extremalGroupMass (k : ℕ) : ℝ :=
  3/2 + ∫ x in (0:ℝ)..1, extremalKernel k x

private theorem beta_three (k : ℕ) :
    (∫ x in (0:ℝ)..1, (1-x)^3*x^k) =
      1/((k:ℝ)+1) - 3/((k:ℝ)+2) + 3/((k:ℝ)+3) - 1/((k:ℝ)+4) := by
  have h (p : ℕ) : IntervalIntegrable (fun x : ℝ => x^p) volume 0 1 :=
    (continuous_id.pow p).intervalIntegrable _ _
  have h1 := (h (k+1)).const_mul (3:ℝ)
  have h2 := (h (k+2)).const_mul (3:ℝ)
  have hr (x : ℝ) : (1-x)^3*x^k = x^k-3*x^(k+1)+3*x^(k+2)-x^(k+3) := by
    simp only [pow_add]
    ring
  simp_rw [hr]
  rw [intervalIntegral.integral_sub (((h k).sub h1).add h2) (h (k+3)),
    intervalIntegral.integral_add ((h k).sub h1) h2,
    intervalIntegral.integral_sub (h k) h1]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow
    (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

private theorem extremalGroupMass_eval (k : ℕ) :
    extremalGroupMass k =
      9/4 + 2/504 - (1/((k:ℝ)+1) - 3/((k:ℝ)+2) + 3/((k:ℝ)+3) - 1/((k:ℝ)+4)) := by
  have h (p : ℕ) : IntervalIntegrable (fun x : ℝ => (1-x)^3*x^p) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 3).mul (continuous_id.pow p)).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun x : ℝ => (1-x)^3) volume 0 1 := by
    simpa only [pow_zero, mul_one] using h 0
  have he (x : ℝ) : extremalKernel k x = 1-(1-x)^3+(2*((1-x)^3*x^5)-(1-x)^3*x^k) := by
    unfold extremalKernel
    ring
  have hzero : (∫ x in (0:ℝ)..1, (1-x)^3) = 1/4 := by
    simpa only [pow_zero, mul_one] using (beta_three 0).trans (by norm_num)
  have hfive : (∫ x in (0:ℝ)..1, (1-x)^3*x^5) = 1/504 :=
    (beta_three 5).trans (by norm_num)
  unfold extremalGroupMass
  simp_rw [he]
  rw [intervalIntegral.integral_add (h1.sub h0) (((h 5).const_mul 2).sub (h k)),
    intervalIntegral.integral_sub h1 h0,
    intervalIntegral.integral_sub ((h 5).const_mul 2) (h k),
    intervalIntegral.integral_const_mul, hzero, hfive, beta_three]
  norm_num [intervalIntegral.integral_const]
  ring

/-- Smaller unions give a strict loss; disjoint size-five tests attain the sharp group value. -/
theorem extremalGroupMass_eq_iff {k : ℕ} (hk : k ≤ 10) :
    extremalGroupMass k ≤ 4*sharp ∧ (extremalGroupMass k = 4*sharp ↔ k = 10) := by
  rw [extremalGroupMass_eval, sharp]
  interval_cases k <;> norm_num

#print axioms bernoulliProb_rectangle
#print axioms bernoulliProb_extremal
#print axioms extremalGroupMass_eq_iff


private theorem exists_true_iff_not_allFailure {α : Type*} (L : Finset α) (w : α → Bool) :
    (∃ t ∈ L, w t = true) ↔ ¬allFailure L w := by
  classical
  simp only [allFailure, not_forall, Bool.not_eq_false, exists_prop]

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The comparisons needed at vertex `v` to win the closed neighborhood of `c`. -/
def closedCompetitors (c v : V) : Finset V :=
  (insert c (G.neighborFinset c)).erase v

@[simp] theorem mem_closedCompetitors {c v u : V} :
    u ∈ closedCompetitors G c v ↔ (u = c ∨ G.Adj c u) ∧ u ≠ v := by
  simp [closedCompetitors, and_comm]

private theorem leaf_competitors {c v : V} (hc : c ∈ leafNeighbors G v) :
    closedCompetitors G c v = {c} := by
  obtain ⟨hvc, hd⟩ := (mem_leafNeighbors G).mp hc
  obtain ⟨t, _, ht⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  ext w
  rw [mem_closedCompetitors, mem_singleton]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact h
    · exact (hne ((ht w h).trans (ht v hvc.symm).symm)).elim
  · rintro rfl
    exact ⟨Or.inl rfl, hvc.ne.symm⟩

/-- The concrete graph event for a vertex with attached leaves and exactly two core
neighbors reduces to the extremal DNF without splitting any comparison. -/
theorem chosenByFlags_iff_extremalFlags {a b v : V}
    (hcore : coreNeighbors G v = {a,b}) (hL : (leafNeighbors G v).Nonempty) (w : V → Bool) :
    chosenByFlags G v w ↔
      extremalFlags (closedCompetitors G a v) (closedCompetitors G b v) (leafNeighbors G v) w := by
  rw [extremalFlags, ← exists_true_iff_not_allFailure]
  have htest (c : V) : (∀ z, (z=c ∨ G.Adj c z) → z ≠ v → w z = true) ↔
      allSuccess (closedCompetitors G c v) w := by
    constructor
    · intro h z hz
      have hcz := (mem_closedCompetitors G).mp hz
      exact h z hcz.1 hcz.2
    · intro h z hz hne
      exact h z ((mem_closedCompetitors G).mpr ⟨hz,hne⟩)
  constructor
  · rintro ⟨c, rfl | hvc, hwin⟩
    · obtain ⟨t,ht⟩ := hL
      have hadj := ((mem_leafNeighbors G).mp ht).1
      exact Or.inl ⟨t, ht, hwin t (Or.inr hadj) hadj.ne.symm⟩
    · by_cases hdeg : G.degree c = 1
      · exact Or.inl ⟨c, (mem_leafNeighbors G).mpr ⟨hvc,hdeg⟩,
          hwin c (Or.inl rfl) hvc.ne.symm⟩
      · have hpos := hvc.degree_pos_right
        have hc := (mem_coreNeighbors G).mpr ⟨hvc, show 2 ≤ G.degree c by omega⟩
        rw [hcore, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Or.inr (Or.inl ((htest _).mp hwin))
        · exact Or.inr (Or.inr ((htest _).mp hwin))
  · rintro (⟨c, hc, hw⟩ | ha | hb)
    · refine ⟨c, Or.inr ((mem_leafNeighbors G).mp hc).1, (htest c).mpr ?_⟩
      rw [leaf_competitors G hc]
      intro z hz
      exact (mem_singleton.mp hz).symm ▸ hw
    · have hma : a ∈ coreNeighbors G v := by rw [hcore]; simp
      exact ⟨a, Or.inr ((mem_coreNeighbors G).mp hma).1, (htest a).mpr ha⟩
    · have hmb : b ∈ coreNeighbors G v := by rw [hcore]; simp
      exact ⟨b, Or.inr ((mem_coreNeighbors G).mp hmb).1, (htest b).mpr hb⟩

/-- The exact extremal-group expectation from the concrete flag integral. -/
theorem groupMass_eq_extremal_of_flags {v a b : V} (prob : V → ℝ)
    (hp : prob v = ∫ x in (0:ℝ)..1, bernoulliProb x (chosenByFlags G v))
    (hcore : coreNeighbors G v = {a,b})
    (hA : (closedCompetitors G a v).card = 5) (hB : (closedCompetitors G b v).card = 5)
    (hL : (leafNeighbors G v).card = 3)
    (hAL : Disjoint (closedCompetitors G a v) (leafNeighbors G v))
    (hBL : Disjoint (closedCompetitors G b v) (leafNeighbors G v)) :
    groupMass G prob v =
      extremalGroupMass (closedCompetitors G a v ∪ closedCompetitors G b v).card := by
  have hL' : (leafNeighbors G v).Nonempty := Finset.card_pos.mp (by omega)
  have he : chosenByFlags G v =
      extremalFlags (closedCompetitors G a v) (closedCompetitors G b v) (leafNeighbors G v) :=
    funext (fun w => propext (chosenByFlags_iff_extremalFlags G hcore hL' w))
  rw [groupMass, hp, he, hL, extremalGroupMass]
  simp_rw [bernoulliProb_extremal _ _ _ _ hAL hBL hA hB hL]
  ring

#print axioms chosenByFlags_iff_extremalFlags
#print axioms groupMass_eq_extremal_of_flags

end Graph
end KiwiLean.AuditC3
