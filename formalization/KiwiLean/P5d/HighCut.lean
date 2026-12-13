import KiwiLean.P5d.WalkComparison

/-! Exact probabilities for a finite window followed by an arbitrary
measurable event on the remaining letters. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n m u : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}
    {A D : Set (ℕ → VectorD d)}

structure LocalEvent (n : ℕ) (A : Set (ℕ → VectorD d)) : Prop where
  measurable : MeasurableSet A
  local_iff : ∀ x y, (∀ j < n, x j = y j) → (x ∈ A ↔ y ∈ A)

theorem shift_measurable (k : ℕ) : Measurable (shiftWord k (E := VectorD d)) :=
  measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (k+i))

theorem LocalEvent.inter (hA : LocalEvent n A) (hD : LocalEvent n D) :
    LocalEvent n (A ∩ D) :=
  ⟨hA.measurable.inter hD.measurable, fun x y h ↦
    and_congr (hA.local_iff x y h) (hD.local_iff x y h)⟩

theorem LocalEvent.preimage (hA : LocalEvent n A)
    (hx : ∀ i < n, Measurable (fun ω ↦ X ω i)) : MeasurableSet (X ⁻¹' A) := by
  let W (ω : Ω) (i : Fin n) := X ω i.val
  have hw : Measurable W := measurable_pi_iff.mpr (fun i ↦ hx i.val i.isLt)
  have he : X ⁻¹' A = (extendWord ∘ W) ⁻¹' A := by
    ext ω
    apply hA.local_iff
    intro i hi
    simp only [Function.comp_apply,W,extendWord,dite_eq_left hi]
  rw [he]
  exact hA.measurable.preimage ((extendWord_measurable n).comp hw)

theorem shift_law (h : WalkIID X μ) (k : ℕ) :
    IdentDistrib (shiftWord k ∘ X) X μ μ :=
  IdentDistrib.pi (X := fun i ω ↦ X ω (k+i)) (Y := fun i ω ↦ X ω i)
    (fun i ↦ (h.identical (k+i)).symm.trans (h.identical i))
    (h.independent.precomp (show Function.Injective (fun i ↦ k+i) from
      fun _ _ he ↦ Nat.add_left_cancel he)) h.independent

theorem cut (h : WalkIID X μ) (hA : LocalEvent n A) (hD : MeasurableSet D) :
    μ.real (X ⁻¹' (A ∩ shiftWord n ⁻¹' D)) =
      μ.real (X ⁻¹' A) * μ.real (X ⁻¹' D) := by
  let M (k : ℕ) := MeasurableSpace.comap (fun ω ↦ X ω k) inferInstance
  have hm (k : ℕ) : M k ≤ ‹MeasurableSpace Ω› :=
    ((measurable_pi_apply k).comp h.measurable).comap_le
  have hd : Disjoint (Set.Iio n) (Set.Ici n) :=
    Set.disjoint_left.mpr (fun _ hx hy ↦ not_lt_of_ge (show n ≤ _ from hy) hx)
  have hi : IndepSet (X ⁻¹' A) ((shiftWord n ∘ X) ⁻¹' D) μ := by
    apply (indep_iSup_of_disjoint hm h.independent.iIndep hd).indepSet_of_measurableSet
    · let _ : MeasurableSpace Ω := ⨆ i ∈ Set.Iio n, M i
      apply hA.preimage
      intro i hi
      exact Measurable.of_comap_le
        (le_iSup₂_of_le i (show i ∈ Set.Iio n from hi) le_rfl)
    · let _ : MeasurableSpace Ω := ⨆ i ∈ Set.Ici n, M i
      apply hD.preimage
      apply measurable_pi_iff.mpr
      intro i
      exact Measurable.of_comap_le
        (le_iSup₂_of_le (n+i) (show n+i ∈ Set.Ici n from Nat.le_add_right n i) le_rfl)
  have hh : μ ((shiftWord n ∘ X) ⁻¹' D) = μ (X ⁻¹' D) := (shift_law h n).measure_mem_eq hD
  have he := hi.measure_inter_eq_mul
  rw [hh] at he
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

def scores (n u : ℕ) : Set (ℕ → VectorD d) := {x | u ≤ strictLis n x}

theorem scores_local (n u : ℕ) : LocalEvent n (scores (d := d) n u) := by
  refine ⟨(strict_wordScore d).measurable n u,?_⟩
  intro x y he
  exact iff_of_eq (congrArg (u ≤ ·) ((strict_wordScore d).locality he))

def excursionOK (n : ℕ) (R : ℝ) : Set (ℕ → VectorD d) :=
  {x | ∀ i ≤ n, ‖walk x i‖ ≤ R}

theorem walk_local {x y : ℕ → VectorD d} (he : ∀ j < n, x j = y j) (hi : m ≤ n) :
    walk x m = walk y m :=
  sum_congr rfl (fun j hj ↦ he j ((mem_range.mp hj).trans_le hi))

theorem excursion_local (n : ℕ) (R : ℝ) : LocalEvent n (excursionOK (d := d) n R) := by
  constructor
  · simp only [excursionOK,Set.ofPred_forall]
    iterate 2 (apply MeasurableSet.iInter; intro)
    exact measurableSet_le (vector_walk_measurable _).norm measurable_const
  · intro x y he
    exact forall_congr' (fun i ↦ forall_congr' (fun hi ↦
      iff_of_eq (congrArg (fun z ↦ ‖z‖ ≤ R) (walk_local he hi))))

def jump (n : ℕ) (r : ℝ) : Set (ℕ → VectorD d) :=
  {x | ∀ c, r < walk x n c}

theorem jump_local (n : ℕ) (r : ℝ) : LocalEvent n (jump (d := d) n r) := by
  constructor
  · simp only [jump,Set.ofPred_forall]
    apply MeasurableSet.iInter
    exact fun i ↦ measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp (vector_walk_measurable _))
  · intro x y he
    exact iff_of_eq (congrArg (fun z : VectorD d ↦ ∀ c, r < z c) (walk_local he le_rfl))

#print axioms cut
end
end KiwiLean.P5d.High
