import KiwiLean.P5a.DualMeasurable

/-! Any measurable auxiliary register may be carried alongside the two
clocks, updated from the same streamed slot at each event. This is the
one-step tower rule for a bounded test on such a register. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Renewal
noncomputable section

variable {α : Type*} [MeasurableSpace α]
  {π : Measure Proposal} [IsProbabilityMeasure π]

theorem slot_average {Y : Tape → α}
    (i : ℕ) (hy : Measurable Y) (hp : ∀ x y, (∀ j < i, x j = y j) → Y x = Y y)
    {f : α × Proposal × ℝ → ℝ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ ω, f (Y ω,ω i) ∂source π) =
      ∫ ω, ∫ p, ∫ t, f (Y ω,p,t) ∂unitLaw ∂π ∂source π := by
  have hi : IndepFun Y (fun ω : Tape ↦ ω i) (source π) := by
    refine Forest.indep_of_disjoint (Classical.arbitrary (Proposal × ℝ))
      (tape_law π).indep (fun j ↦ measurable_pi_apply j)
      (Set.Iio_disjoint_Ici (le_refl i)) hy (measurable_pi_apply i) ?_ ?_
    · exact fun x y he ↦ hp x y (fun _ hj ↦ he hj)
    · exact fun _ _ he ↦ he (Set.mem_Ici.mpr le_rfl)
  have he := hi.map_prod_eq_prod_map_map hy.aemeasurable (measurable_pi_apply i).aemeasurable
  rw [slot_law] at he
  have hint : Integrable f (((source π).map Y).prod (π.prod unitLaw)) :=
    (integrable_const 1).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  rw [← integral_map (hy.prodMk (measurable_pi_apply i)).aemeasurable hf.aestronglyMeasurable,
    he,integral_prod f hint,integral_map hy.aemeasurable hint.integral_prod_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  exact integral_prod (fun z ↦ f (Y ω,z)) ((integrable_const 1).mono'
    (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ hb (Y ω,z)))

abbrev Update (α : Type*) := State × α × Proposal × ℝ → α

def carry (R : ℝ) (N : ℕ) (A : Update α) (a : α) : ℕ → Tape → α
  | 0, _ => a
  | i+1, ω => A (path R N i ω,carry R N A a i ω,ω i)

variable (R : ℝ) (N : ℕ) {A : Update α} (a : α) (i : ℕ)

theorem carry_meas (ha : Measurable A) : Measurable (carry R N A a i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih => exact ha.comp ((path_meas R N i).prodMk (ih.prodMk (measurable_pi_apply i)))

omit [MeasurableSpace α] in
theorem carry_prefix (A : Update α) (u v : Tape)
    (h : ∀ j < i, u j = v j) : carry R N A a i u = carry R N A a i v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' : ∀ j < i, u j = v j := fun j hj ↦ h j (by omega)
    rw [carry,carry,path_prefix R N i u v h',ih h',h i (by omega)]

theorem carry_value (ha : Measurable A) {v : α → ℝ}
    (hv : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1)
    (h : ∀ s x, (∫ p, ∫ t, v (A (s,x,p,t)) ∂unitLaw ∂π) = v x) :
    (∫ ω, v (carry R N A a i ω) ∂source π) = v a := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    let Y (ω : Tape) := (path R N i ω,carry R N A a i ω)
    have hy : Measurable Y := (path_meas R N i).prodMk (carry_meas R N a i ha)
    have hpre (u v : Tape) (hp : ∀ j < i, u j = v j) : Y u = Y v :=
      Prod.ext (path_prefix R N i u v hp) (carry_prefix R N a i A u v hp)
    let f (z : (State × α) × Proposal × ℝ) := v (A (z.1.1,z.1.2,z.2))
    have hf : Measurable f := hv.comp (ha.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hh : ∀ z, ‖f z‖ ≤ 1 := fun _ ↦ hb _
    change (∫ ω, f (Y ω,ω i) ∂source π) = _
    rw [slot_average i hy hpre hf hh,← ih]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ h (path R N i ω) (carry R N A a i ω))

#print axioms carry_value
end
end KiwiLean.P5a.Crossing.Dual
