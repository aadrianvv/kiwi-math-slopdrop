import KiwiLean.R404.Dec23GPSUnstablePivot

/-! Exact independent activation factor outside the saved critical mask.
The supremum covers every possible switched assignment at every time,
not just a preselected time or ordering. This is the finite-map part of
the discrete GPS cutoff stability estimate, not its multiscale arm bound. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.GPSCutoff
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem possible_congr (E : Set (I → Bool)) (base : I → Bool) (i : I) (a b : I → Bool)
    (same : ∀ j, j≠i → a j=b j) : possible E base i a ↔ possible E base i b := by
  constructor <;> rintro ⟨v,h,s⟩ <;> refine ⟨v,fun j n d => ?_,s⟩
  · rw [← same j n];exact h j n d
  · rw [same j n];exact h j n d

theorem unstable_activation_factor (E : Set (I → Bool)) (base : I → Bool) (i : I) (q : Icc (0:ℝ) 1) :
    (finiteColorLaw q).real ({a : I → Bool | a i=true} ∩ {a | possible E base i a}) =
      q.val*(finiteColorLaw q).real {a | possible E base i a} := by
  let μ : Measure (I → Bool) := finiteColorLaw q
  let L : Set I := {i}
  let T : Set I := {j | j≠i}
  have dis : Disjoint L T := disjoint_left.mpr (fun k hk ht => ht (mem_singleton_iff.mp hk))
  have ind : iIndepFun (fun j (a : I → Bool) => a j) μ :=
    iIndepFun_infinitePi (P:=fun _ : I => bernoulliMeasure true false q)
      (X:=fun _ : I => id) (fun _ => measurable_id)
  let A : Set (L → Bool) := {a | a ⟨i,mem_singleton i⟩=true}
  let fill (v : T → Bool) (j : I) := if h : j≠i then v ⟨j,h⟩ else false
  let B : Set (T → Bool) := {v | possible E base i (fill v)}
  have H := (ind.indepFun_set L T dis (fun j => measurable_pi_apply j)).measure_inter_preimage_eq_mul
    A B (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  have B' : (fun a : I → Bool => fun j : T => a j.val) ⁻¹' B = {a | possible E base i a} := by
    ext a
    exact possible_congr E base i _ _ (fun j n => by simp [fill,n])
  change μ ({a : I → Bool | a i=true} ∩ ((fun a : I → Bool => fun j : T => a j.val) ⁻¹' B)) =
    μ {a : I → Bool | a i=true} * μ ((fun a : I → Bool => fun j : T => a j.val) ⁻¹' B) at H
  rw [B'] at H
  have mass : μ.real {a : I → Bool | a i=true} = q.val := by
    change μ.real ((fun a : I → Bool => a i) ⁻¹' {true})=_
    rw [← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton true)]
    unfold μ finiteColorLaw
    rw [Measure.infinitePi_map_eval,bernoulliMeasure_real_apply q (measurableSet_singleton true)]
    simp
  change μ.real _ = _
  rw [measureReal_def,H,ENNReal.toReal_mul,← measureReal_def,mass]
  rfl

theorem discrete_cutoff_bound (E : Set (I → Bool)) (base : I → Bool) (keep : Set I) (q : Icc (0:ℝ) 1) :
    (finiteColorLaw q).real {a | discrepancy E base keep a} ≤
      q.val*∑ i, (finiteColorLaw q).real {a | i∉keep ∧ possible E base i a} := by
  let J (i : I) := {a : I → Bool | a i=true} ∩ {a | i∉keep ∧ possible E base i a}
  have sub : {a | discrepancy E base keep a} ⊆ ⋃ i, J i := by
    intro a bad
    obtain ⟨i,no,act,p⟩ := discrepancy_exposes E base a keep bad
    exact mem_iUnion.mpr ⟨i,act,no,p⟩
  refine ((measureReal_mono (μ:=finiteColorLaw q) sub).trans (measureReal_iUnion_fintype_le J)).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : i∈keep
  · simp [J,a]
  · simpa only [J,a,not_false_eq_true,true_and] using unstable_activation_factor E base i q

#print axioms unstable_activation_factor
#print axioms discrete_cutoff_bound
end KiwiLean.R404.GPSCutoff
