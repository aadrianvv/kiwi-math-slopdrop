module

public import KiwiLean.P5a.StackLawBasic
public import KiwiLean.P5a.Graft
public import KiwiLean.P5a.GraftLaw

/-! The Galton–Watson law of a complete grafted array. Each row uses a
random number of roots determined by earlier rows. The argument works
on every independent array and does not impose a population cutoff. -/

@[expose] public section
namespace KiwiLean.P5a.Forest

open ProbabilityTheory MeasureTheory
open Query (Grid)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Grid → Ω → Tree}
    {a : ℕ} {p : PMF Tree}

theorem measurable_row (hm : ∀ j, Measurable (X j)) (i r n : ℕ) :
    Measurable (fun ω => row (fun j => X j ω) i r n) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp_rw [row_succ]
    exact (measurable_of_countable (Function.uncurry (List.cons (α := Tree)))).comp
      ((hm _).prodMk ih)

theorem measurable_stack (hm : ∀ j, Measurable (X j)) (a i k m : ℕ) :
    Measurable (fun ω => stack a (fun j => X j ω) i k m) := by
  induction k generalizing i m with
  | zero => simp [stack]
  | succ k ih =>
    simp only [stack]
    exact measurable_choice (measurable_row hm i 0 m)
      (fun f => ih (i+1) (generation a f).length)
      (fun f => measurable_of_countable (graft a f))

private theorem row_congr {x y : Grid → Tree} {i r n : ℕ}
    (he : ∀ j < n, x (i,r+j+1) = y (i,r+j+1)) : row x i r n = row y i r n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row_succ, row_succ, he n (by omega), ih (fun j hj => he j (by omega))]

private theorem stack_congr {x y : Grid → Tree} (a i k m : ℕ)
    (he : ∀ r ≥ i, ∀ j, x (r,j) = y (r,j)) : stack a x i k m = stack a y i k m := by
  induction k generalizing i m with
  | zero => simp [stack]
  | succ k ih =>
    have hr : row x i 0 m = row y i 0 m := row_congr (fun _ _ => he i le_rfl _)
    rw [stack, stack, hr, ih _ _ (fun r hr => he r (by omega))]

private theorem row_indep (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j)) (i r n : ℕ) :
    IndepFun (X (i,r+n+1)) (fun ω => row (fun j => X j ω) i r n) μ := by
  let S : Set Grid := {(i,r+n+1)}
  refine indep_of_disjoint (.node []) hi hm (S := S) (T := Sᶜ) disjoint_compl_right
    (measurable_pi_apply (i,r+n+1)) (measurable_row (fun j => measurable_pi_apply j) i r n)
    (fun _ _ he => he (Set.mem_singleton _)) ?_
  intro x y he
  exact row_congr fun j hj => he (by simp [S]; omega)

private theorem row_stack_indep (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (a i k m l : ℕ) :
    IndepFun (fun ω => row (fun j => X j ω) i 0 m)
      (fun ω => stack a (fun j => X j ω) (i+1) k l) μ := by
  let S : Set Grid := {p | p.1 = i}
  refine indep_of_disjoint (.node []) hi hm (S := S) (T := Sᶜ) disjoint_compl_right
    (measurable_row (fun j => measurable_pi_apply j) i 0 m)
    (measurable_stack (fun j => measurable_pi_apply j) a (i+1) k l)
    (fun _ _ he => row_congr fun _ _ => he (show (_, _) ∈ S from rfl)) ?_
  intro x y he
  exact stack_congr a (i+1) k l fun r hr _ => he (by simp [S]; omega)

/-- A fixed block of roots in traversal order has the product forest law. -/
theorem row_law (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (hl : ∀ j, HasLaw (X j) p.toMeasure μ) (i r n : ℕ) :
    HasLaw (fun ω => row (fun j => X j ω) i r n) (forestLaw p n).toMeasure μ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  induction n with
  | zero =>
    refine ⟨(measurable_row hm _ _ _).aemeasurable, ?_⟩
    simp [row, Measure.map_const, PMF.toMeasure_pure]
  | succ n ih =>
    simp only [row_succ, forestLaw_succ]
    exact hasLaw_choice (q := fun _ => forestLaw p n) List.cons (hm (i,r+n+1))
      (fun _ => measurable_row hm i r n) (fun _ => measurable_of_countable _)
      (hl _) (fun _ => ih) (fun _ => row_indep hi hm i r n)

/-- A stack of `k` fresh rows, each supplying `a` generations, has exactly
the forest law at depth `k*a`. -/
theorem stack_law (hi : iIndepFun X μ) (hm : ∀ j, Measurable (X j))
    (hl : ∀ j, HasLaw (X j) (treeLaw a).toMeasure μ) (i k m : ℕ) :
    HasLaw (fun ω => stack a (fun j => X j ω) i k m)
      (forestLaw (treeLaw (k*a)) m).toMeasure μ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  induction k generalizing i m with
  | zero =>
    refine ⟨(measurable_stack hm _ _ _ _).aemeasurable, ?_⟩
    simp [stack, forestLaw_pure, Measure.map_const, PMF.toMeasure_pure]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*a) a, ← forestLaw_graft]
    simp only [stack]
    exact hasLaw_choice (q := fun f => forestLaw (treeLaw (k*a)) (generation a f).length)
      (graft a) (measurable_row hm i 0 m)
      (fun f => measurable_stack hm a (i+1) k (generation a f).length)
      (fun _ => measurable_of_countable _) (row_law hi hm hl i 0 m)
      (fun f => ih (i+1) (generation a f).length)
      (fun f => row_stack_indep hi hm a i k m (generation a f).length)

end KiwiLean.P5a.Forest
