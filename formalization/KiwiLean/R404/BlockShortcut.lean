import KiwiLean.R404.BlockComparison

/-! Transform arbitrary inner changes into resampling changes using
monochromatic detours on the larger block. Everything is conditional on
the outside colours. In particular no independence of a pivotal event
and an overlapping circuit is required. -/

noncomputable section
namespace KiwiLean.R404.Block
open Set MeasureTheory
open scoped Classical
variable {α : Type*}

def possible (A : Set (Board α)) (B : Set α) : Set (Board α) :=
  {x | ∃ y, refill B x y ∈ A}

theorem refill_mono (B : Set α) {x y u v : Board α} (h : colorBelow x y) (k : colorBelow u v) :
    colorBelow (refill B x u) (refill B y v) := by
  intro i
  by_cases hi : i ∈ B
  · simpa only [refill,ite_eq_left hi] using k i
  simpa only [refill,ite_eq_right hi] using h i

theorem possible_inc {A : Set (Board α)} (ha : IncreasingColors A) (B : Set α) :
    IncreasingColors (possible A B) := by
  rintro x y ⟨z,hz⟩ h
  exact ⟨z,ha hz (refill_mono B h (fun _ q => q))⟩

theorem possible_dec {A : Set (Board α)} (ha : DownwardColors A) (B : Set α) :
    DownwardColors (possible A B) := by
  rintro x y ⟨z,hz⟩ h
  exact ⟨z,ha hz (refill_mono B h (fun _ q => q))⟩

variable [Fintype α] (p : Icc (0:ℝ) 1)

theorem downward_harris {U V : Set (Board α)} (hu : DownwardColors U) (hv : DownwardColors V) :
    (finiteColorLaw p).real U * (finiteColorLaw p).real V ≤ (finiteColorLaw p).real (U ∩ V) := by
  have up {S : Set (Board α)} (d : DownwardColors S) : IncreasingColors Sᶜ :=
    fun _ _ h l hx => h (d hx l)
  have h := finiteColorLaw_harris p (up hu) (up hv)
  rw [← compl_union,measureReal_compl (to_countable _).measurableSet,
    measureReal_compl (to_countable _).measurableSet,measureReal_compl (to_countable _).measurableSet,
    probReal_univ] at h
  linarith only [h,measureReal_union_add_inter (μ := finiteColorLaw p) (s := U)
    (to_countable V).measurableSet]

theorem shortcut {A U V : Set (Board α)} {B C : Set α} {c : ℝ} (ha : IncreasingColors A)
    (hu : IncreasingColors U) (hv : DownwardColors V)
    (cu : c ≤ (finiteColorLaw p).real U) (cv : c ≤ (finiteColorLaw p).real V)
    (yes : ∀ x y, y ∈ U → refill C x y ∈ possible A B → refill C x y ∈ A)
    (no : ∀ x y, y ∈ V → refill C x y ∈ possible Aᶜ B → refill C x y ∉ A) :
    c * (finiteColorLaw p).real (swing A B) ≤ 2 * loss p A C := by
  apply swing_le_loss
  · intro x
    have inc : IncreasingColors (refill C x ⁻¹' possible A B) :=
      fun _ _ h l => possible_inc ha B h (refill_mono C (fun _ q => q) l)
    refine le_trans (mul_le_mul_of_nonneg_right cu (measureReal_nonneg (μ := finiteColorLaw p))) ?_
    have sub : refill C x ⁻¹' swing A B ⊆ refill C x ⁻¹' possible A B := fun _ h => h.1
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) measureReal_nonneg).trans
      ((finiteColorLaw_harris p hu inc).trans (measureReal_mono fun y h => yes x y h.1 h.2))
  intro x
  have dec : DownwardColors (refill C x ⁻¹' possible Aᶜ B) :=
    fun _ _ h l => possible_dec ha.compl_downward B h (refill_mono C (fun _ q => q) l)
  refine le_trans (mul_le_mul_of_nonneg_right cv (measureReal_nonneg (μ := finiteColorLaw p))) ?_
  have sub : refill C x ⁻¹' swing A B ⊆ refill C x ⁻¹' possible Aᶜ B := fun _ h => h.2
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) measureReal_nonneg).trans
    ((downward_harris p hv dec).trans (measureReal_mono fun y h => no x y h.1 h.2))

#print axioms shortcut
end KiwiLean.R404.Block
