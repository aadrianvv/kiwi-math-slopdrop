module

public import KiwiLean.P5a.TreeGeneration
public import KiwiLean.P5a.GraftBasic

/-!
# Cutting a random forest off at a fixed time and depth

The forest survives to depth b only if one of its m roots does. For the time
cutoff, charge two steps for every vertex in generations zero through b. On
extinction by generation b this charge is exactly the contour length.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

open Finset MeasureTheory
open scoped ENNReal

private theorem pmf_indicator {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (A : Set α) :
    massSum p (A.indicator (fun _ => 1)) = p.toMeasure A := by
  classical
  rw [massSum, PMF.toMeasure_apply_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [hx]

private theorem pmf_mono {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ x, f x ≤ g x) : massSum p f ≤ massSum p g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _

private theorem pmf_add {α : Type*} (p : PMF α) (f g : α → ℝ≥0∞) :
    massSum p (fun x => f x + g x) = massSum p f + massSum p g := by
  simp only [massSum, mul_add, ENNReal.tsum_add]

private theorem pmf_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) :
    massSum p (fun _ => c) = c := by
  rw [massSum, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem forest_subadd (p : PMF Tree) (m : ℕ) (F : List Tree → ℝ≥0∞)
    (h₀ : F [] = 0) (hs : ∀ t f, F (t :: f) ≤ F [t] + F f) :
    massSum (forestLaw p m) F ≤ m * massSum p (fun t => F [t]) := by
  induction m with
  | zero => simp [massSum_pure, h₀]
  | succ m ih =>
    rw [forestLaw_succ, massSum_bind, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine le_trans (b := massSum p (fun t => F [t] + massSum (forestLaw p m) F)) ?_ ?_
    · refine pmf_mono p fun t => ?_
      rw [massSum_map]
      refine (pmf_mono _ (hs t)).trans_eq ?_
      rw [pmf_add, pmf_const]
    · rw [pmf_add, pmf_const]
      exact add_le_add le_rfl ih

/-- The survival probability for a forest of m roots, by a union bound over roots. -/
theorem forest_survival_le (b m : ℕ) :
    (forestLaw (treeLaw b) m).toMeasure.real {f | generation b f ≠ []} ≤
      (m : ℝ) / (1 + b) := by
  classical
  let A := {f : List Tree | generation b f ≠ []}
  let U := {t : Tree | generation b [t] ≠ []}
  let F := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hs : ∀ t f, F (t :: f) ≤ F [t] + F f := by
    intro t f
    rw [show t :: f = [t] ++ f from rfl]
    simp only [F, A, Set.indicator_apply, Set.mem_ofPred_eq, generation_append]
    by_cases ht : generation b [t] = [] <;> by_cases hf : generation b f = [] <;>
      simp [ht, hf]
  have hm := forest_subadd (treeLaw b) m F (by simp [F, A, generation_nil]) hs
  have he : (fun t : Tree => F [t]) = U.indicator (fun _ => 1) := by
    funext t
    simp [F, U, A, Set.indicator_apply]
  rw [he, pmf_indicator, pmf_indicator] at hm
  have hu : (treeLaw b).toMeasure.real U = 1 / (1 + (b : ℝ)) := by
    have heq : U = {t | (generation b [t]).length = 0}ᶜ := by
      ext t
      simp [U]
    rw [heq, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
      treeLaw_generation, generationMass]
    field_simp
    ring
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
  exact hh.trans_eq (by rw [← measureReal_def, hu]; ring)

private theorem tree_generation_mean {j b : ℕ} (hj : j ≤ b) :
    massSum (treeLaw b) (fun t => ((generation j [t]).length : ℝ≥0∞)) = 1 := by
  let f := fun t : Tree => (generation j [t]).length
  let p := (treeLaw b).map f
  have hp (l : ℕ) : p l = ENNReal.ofReal (generationMass j l) := by
    rw [← PMF.toMeasure_apply_singleton p l (measurableSet_singleton _)]
    unfold p
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (measurableSet_singleton _)]
    have he := treeLaw_generation_add j (b-j) l
    rw [Nat.add_sub_of_le hj] at he
    rw [← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have hsum := hasSum_generation_mean j
  have heq : massSum p (fun l => (l : ℝ≥0∞)) = 1 := by
    have he := ENNReal.ofReal_tsum_of_nonneg (fun l =>
      mul_nonneg (generationMass_nonneg j l) (Nat.cast_nonneg l)) hsum.summable
    rw [hsum.tsum_eq, ENNReal.ofReal_one] at he
    rw [he]
    refine tsum_congr fun l => ?_
    rw [hp, ENNReal.ofReal_mul (generationMass_nonneg _ _), ENNReal.ofReal_natCast]
  unfold p at heq
  rw [massSum_map] at heq
  exact heq

private theorem contour_append_length (f g : List Tree) :
    (contour (f ++ g)).length = (contour f).length + (contour g).length := by
  induction f with
  | nil => simp [contour]
  | cons t f ih =>
    cases t
    simp only [List.cons_append, contour, List.length_cons, List.length_append, ih]
    omega

private theorem contour_children_length (f : List Tree) :
    (contour f).length = 2 * f.length + (contour (children f)).length := by
  induction f with
  | nil => simp [contour, children]
  | cons t f ih =>
    cases t with
    | node cs =>
      rw [show children (.node cs :: f) = cs ++ children f by simp [children],
        contour_append_length, contour, List.length_cons, List.length_append, List.length_cons,
        List.length_cons, ih]
      omega

/-- If generation b has died out the contour traverses precisely two steps
for each vertex in the finite generation sum. -/
theorem contour_length_extinct {f : List Tree} {b : ℕ} (hf : generation b f = []) :
    (contour f).length = 2 * ∑ j ∈ range (b+1), (generation j f).length := by
  induction b generalizing f with
  | zero =>
    rw [generation] at hf
    simp [hf, contour]
  | succ b ih =>
    rw [generation] at hf
    rw [contour_children_length, ih hf, sum_range_succ' _ (b+1)]
    simp only [generation]
    omega

private theorem truncated_mean (b m : ℕ) :
    massSum (forestLaw (treeLaw b) m)
      (fun f => ∑ j ∈ range (b+1), ((generation j f).length : ℝ≥0∞)) ≤
      m * ((b : ℝ≥0∞) + 1) := by
  let p := forestLaw (treeLaw b) m
  have hgen : ∀ j ≤ b, massSum p
      (fun f => ((generation j f).length : ℝ≥0∞)) ≤ m := by
    intro j hj
    have he := forest_subadd (treeLaw b) m
      (fun f => ((generation j f).length : ℝ≥0∞)) (by simp) (by
        intro t f
        rw [show t :: f = [t] ++ f from rfl, generation_append, List.length_append, Nat.cast_add])
    rw [tree_generation_mean hj, mul_one] at he
    exact he
  suffices ∀ n ≤ b+1, massSum p (fun f =>
      ∑ j ∈ range n, ((generation j f).length : ℝ≥0∞)) ≤ m * (n : ℝ≥0∞) by
    simpa only [Nat.cast_succ] using this (b+1) le_rfl
  intro n hn
  induction n with
  | zero => simp [pmf_const]
  | succ n ih =>
    simp only [sum_range_succ, pmf_add, Nat.cast_succ, mul_add, mul_one]
    exact add_le_add (ih (by omega)) (hgen n (by omega))

/-- Probability that the generation cutoff or the contour time budget fails. -/
theorem forest_cutoff (b m : ℕ) {n : ℕ} (hn : 0 < n) :
    (forestLaw (treeLaw b) m).toMeasure.real {f | generation b f ≠ [] ∨ n < (contour f).length} ≤
      (m : ℝ) / (1 + b) + 2 * m * (b + 1 : ℝ) / n := by
  let p := forestLaw (treeLaw b) m
  let A := {f : List Tree | generation b f ≠ []}
  let U := {f : List Tree | generation b f = [] ∧ n < (contour f).length}
  have htime : (n : ℝ≥0∞) * p.toMeasure U ≤ 2 * m * (b+1 : ℝ≥0∞) := by
    rw [← pmf_indicator, ← massSum_mul_left, mul_assoc]
    refine le_trans (b := massSum p (fun f => 2 *
      ∑ j ∈ range (b+1), ((generation j f).length : ℝ≥0∞))) (pmf_mono _ ?_) ?_
    · intro f
      by_cases hf : f ∈ U
      · obtain ⟨he, hlen⟩ := hf
        rw [Set.indicator_of_mem (show f ∈ U from ⟨he,hlen⟩), mul_one]
        rw [contour_length_extinct he] at hlen
        exact_mod_cast hlen.le
      · rw [Set.indicator_of_notMem hf, mul_zero]
        exact bot_le
    · rw [massSum_mul_left]
      exact mul_le_mul_right (truncated_mean b m) _
  have ht : p.toMeasure.real U ≤ 2 * m * (b+1 : ℝ) / n := by
    rw [le_div_iff₀' (Nat.cast_pos.mpr hn)]
    have he := ENNReal.toReal_mono (by finiteness) htime
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_one,
      measureReal_def] using he
  have hu := (measureReal_union_le (μ := p.toMeasure) A U).trans
    (add_le_add (forest_survival_le b m) ht)
  refine le_trans (measureReal_mono ?_ (measure_ne_top p.toMeasure _)) hu
  rintro f (h | h)
  · exact Or.inl h
  · by_cases he : generation b f = []
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl he

end KiwiLean.P5a.Forest
