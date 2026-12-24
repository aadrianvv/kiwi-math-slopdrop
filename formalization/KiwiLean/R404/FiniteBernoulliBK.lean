import KiwiLean.R404.FiniteBernoulliHarris

/-! R404: van den Berg--Kesten induction for increasing events on finitely
many independent site colors. Witnesses are sets of frozen site colors; the
induction uses the exact zero and one slices, not an independence premise
for the disjoint-occurrence event. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ENNReal

namespace KiwiLean.R404

/-- Agreement on the specified coordinates suffices for an event. -/
def ColorForces {α : Type*} (W : Set α) (a : α → Bool) (A : Set (α → Bool)) : Prop :=
  ∀ ⦃b⦄, Set.EqOn b a W → b ∈ A

/-- A pair of events with disjoint sufficient coordinate sets. -/
def disjointColorOccurrence {α : Type*} (A B : Set (α → Bool)) : Set (α → Bool) :=
  {a | ∃ W V : Set α, Disjoint W V ∧ ColorForces W a A ∧ ColorForces V a B}

theorem ColorForces.mono_witness {α : Type*} {W V : Set α} {a : α → Bool}
    {A : Set (α → Bool)} (h : ColorForces W a A) (hWV : W ⊆ V) : ColorForces V a A :=
  fun _ hb => h (Set.EqOn.mono hWV hb)

theorem ColorForces.mono_event {α : Type*} {W : Set α} {a : α → Bool}
    {A B : Set (α → Bool)} (h : ColorForces W a A) (hAB : A ⊆ B) : ColorForces W a B :=
  fun _ hb => hAB (h hb)

theorem ColorForces.of_colorBelow {α : Type*} {W : Set α} {a b : α → Bool}
    {A : Set (α → Bool)} (h : ColorForces W b A) (hA : IncreasingColors A)
    (hab : colorBelow a b) : ColorForces W a A := by
  intro z hz
  let y (i : α) := if i ∈ W then b i else z i
  have hy : Set.EqOn y b W := by
    intro i hi
    simp [y, hi]
  apply hA (h hy)
  intro i hi
  by_cases hw : i ∈ W
  · rw [hz hw]
    apply hab i
    simpa [y, hw] using hi
  · simpa [y, hw] using hi

theorem IncreasingColors.disjointColorOccurrence {α : Type*} {A B : Set (α → Bool)}
    (hA : IncreasingColors A) (hB : IncreasingColors B) :
    IncreasingColors (disjointColorOccurrence A B) := by
  rintro a b ⟨W, V, hd, hW, hV⟩ hab
  exact ⟨W, V, hd, hW.of_colorBelow hA hab, hV.of_colorBelow hB hab⟩

theorem disjointColorOccurrence_mono {α : Type*} {A A' B B' : Set (α → Bool)}
    (hA : A ⊆ A') (hB : B ⊆ B') :
    disjointColorOccurrence A B ⊆ disjointColorOccurrence A' B' := by
  rintro a ⟨W, V, hd, hW, hV⟩
  exact ⟨W, V, hd, hW.mono_event hA, hV.mono_event hB⟩

@[simp] theorem disjointColorOccurrence_reindex {α β : Type*} (e : α ≃ β)
    (A B : Set (α → Bool)) :
    (fun b i => (b : β → Bool) (e i)) ⁻¹' disjointColorOccurrence A B =
      disjointColorOccurrence ((fun b i => b (e i)) ⁻¹' A) ((fun b i => b (e i)) ⁻¹' B) := by
  ext b
  constructor
  · rintro ⟨W, V, hd, hW, hV⟩
    refine ⟨e.symm ⁻¹' W, e.symm ⁻¹' V, hd.preimage e.symm, ?_, ?_⟩
    · intro a ha
      apply hW
      intro i hi
      exact ha (by simpa using hi : e i ∈ e.symm ⁻¹' W)
    · intro a ha
      apply hV
      intro i hi
      exact ha (by simpa using hi : e i ∈ e.symm ⁻¹' V)
  · rintro ⟨W, V, hd, hW, hV⟩
    refine ⟨e ⁻¹' W, e ⁻¹' V, hd.preimage e, ?_, ?_⟩
    · intro a ha
      have h := hW (b := fun j => a (e.symm j)) (fun j hj => by
        have hh := ha (x := e.symm j) (by simpa using hj)
        simpa only [e.apply_symm_apply] using hh)
      simpa only [mem_preimage, e.symm_apply_apply] using h
    · intro a ha
      have h := hV (b := fun j => a (e.symm j)) (fun j hj => by
        have hh := ha (x := e.symm j) (by simpa using hj)
        simpa only [e.apply_symm_apply] using hh)
      simpa only [mem_preimage, e.symm_apply_apply] using h

/-- Slice a Boolean cube at its head coordinate. -/
def colorSection {n : ℕ} (A : Set (Fin (n + 1) → Bool)) (b : Bool) :
    Set (Fin n → Bool) :=
  (fun a => Fin.cons b a) ⁻¹' A

theorem IncreasingColors.colorSection {n : ℕ} {A : Set (Fin (n + 1) → Bool)}
    (hA : IncreasingColors A) (b : Bool) : IncreasingColors (colorSection A b) := by
  intro a a' ha h
  apply hA ha
  exact (colorBelow_cons_iff (b, a) (b, a')).mpr ⟨id, h⟩

theorem IncreasingColors.colorSection_mono {n : ℕ} {A : Set (Fin (n + 1) → Bool)}
    (hA : IncreasingColors A) : KiwiLean.R404.colorSection A false ⊆ KiwiLean.R404.colorSection A true := by
  intro a ha
  apply hA ha
  exact (colorBelow_cons_iff (true, a) (false, a)).mpr ⟨fun _ => rfl, fun _ => id⟩

private theorem colorForces_tail {n : ℕ} {A : Set (Fin (n + 1) → Bool)}
    {W : Set (Fin (n + 1))} {a : Fin n → Bool} {b b' : Bool}
    (h : ColorForces W (Fin.cons b a) A) (h₀ : (0 : Fin (n + 1)) ∉ W ∨ b' = b) :
    ColorForces (Fin.succ ⁻¹' W) a (colorSection A b') := by
  intro a' h'
  apply h
  refine Fin.cases ?_ (fun i hi => h' (x := i) hi)
  intro hW
  simpa only [Fin.cons_zero] using h₀.resolve_left (fun hn => hn hW)

private theorem disjointColorOccurrence_section_false {n : ℕ}
    (A B : Set (Fin (n + 1) → Bool)) :
    colorSection (disjointColorOccurrence A B) false ⊆
      disjointColorOccurrence (colorSection A false) (colorSection B false) := by
  rintro a ⟨W, V, hd, hW, hV⟩
  exact ⟨_, _, hd.preimage Fin.succ, colorForces_tail hW (Or.inr rfl),
    colorForces_tail hV (Or.inr rfl)⟩

private theorem disjointColorOccurrence_section_true {n : ℕ}
    (A B : Set (Fin (n + 1) → Bool)) :
    colorSection (disjointColorOccurrence A B) true ⊆
      disjointColorOccurrence (colorSection A true) (colorSection B false) ∪
      disjointColorOccurrence (colorSection A false) (colorSection B true) := by
  rintro a ⟨W, V, hd, hW, hV⟩
  by_cases h : (0 : Fin (n + 1)) ∈ W
  · have h' : (0 : Fin (n + 1)) ∉ V := fun hv => Set.disjoint_left.mp hd h hv
    exact Or.inl ⟨_, _, hd.preimage Fin.succ, colorForces_tail hW (Or.inr rfl),
      colorForces_tail hV (Or.inl h')⟩
  · exact Or.inr ⟨_, _, hd.preimage Fin.succ, colorForces_tail hW (Or.inl h),
      colorForces_tail hV (Or.inr rfl)⟩

theorem eventWeight_union_add_inter {α : Type*} [Fintype α] (w : α → ℝ) (A B : Set α) :
    eventWeight w (A ∪ B) + eventWeight w (A ∩ B) = eventWeight w A + eventWeight w B := by
  unfold eventWeight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [ha, hb]

theorem colorWeight_eventSection {n : ℕ} (p : ℝ) (A : Set (Fin (n + 1) → Bool)) :
    eventWeight (colorWeight p) A =
      p * eventWeight (colorWeight p) (colorSection A true) +
        (1 - p) * eventWeight (colorWeight p) (colorSection A false) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← eventWeight_preimage_equiv e]
  have hw : colorWeight p ∘ e = boolProductWeight p (colorWeight p) :=
    funext fun a => colorWeight_cons p a
  rw [hw, boolProduct_eventWeight]
  rfl

/-- The fair-or-below part of the finite BK induction. -/
theorem colorWeight_disjointOccurrence_fin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (n : ℕ) {A B : Set (Fin n → Bool)} (hA : IncreasingColors A) (hB : IncreasingColors B) :
    eventWeight (colorWeight p) (disjointColorOccurrence A B) ≤
      eventWeight (colorWeight p) A * eventWeight (colorWeight p) B := by
  induction n with
  | zero =>
    let a : Fin 0 → Bool := fun i => Fin.elim0 i
    have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {a} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ => Subsingleton.elim _ _⟩
    have hw : colorWeight p a = 1 := by simp [colorWeight]
    simp only [eventWeight, hu, Finset.sum_singleton, hw]
    by_cases h : a ∈ disjointColorOccurrence A B
    · have hAB : a ∈ A ∧ a ∈ B := by
        obtain ⟨W, V, _, hW, hV⟩ := h
        exact ⟨hW (Set.eqOn_refl a W), hV (Set.eqOn_refl a V)⟩
      simp [h, hAB.1, hAB.2]
    · by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [h, ha, hb]
  | succ n ih =>
    let w : (Fin n → Bool) → ℝ := colorWeight p
    have hw : ∀ a, 0 ≤ w a := colorWeight_nonneg hp (by linarith)
    let A₀ := colorSection A false
    let A₁ := colorSection A true
    let B₀ := colorSection B false
    let B₁ := colorSection B true
    let D₀ := disjointColorOccurrence A₀ B₀
    let D₁ := disjointColorOccurrence A₁ B₀
    let D₂ := disjointColorOccurrence A₀ B₁
    have ham : A₀ ⊆ A₁ := hA.colorSection_mono
    have hbm : B₀ ⊆ B₁ := hB.colorSection_mono
    have hU : eventWeight w (D₁ ∪ D₂) ≤
        eventWeight w D₁ + eventWeight w D₂ - eventWeight w D₀ := by
      have hd := eventWeight_mono hw
        (Set.subset_inter (disjointColorOccurrence_mono ham (Subset.rfl : B₀ ⊆ B₀))
          (disjointColorOccurrence_mono (Subset.rfl : A₀ ⊆ A₀) hbm))
      have he := eventWeight_union_add_inter w D₁ D₂
      linarith
    have hC₀ := eventWeight_mono hw (disjointColorOccurrence_section_false A B)
    have hC₁ := (eventWeight_mono hw (disjointColorOccurrence_section_true A B)).trans hU
    have h₀ : eventWeight w D₀ ≤ eventWeight w A₀ * eventWeight w B₀ :=
      ih (hA.colorSection false) (hB.colorSection false)
    have h₁ : eventWeight w D₁ ≤ eventWeight w A₁ * eventWeight w B₀ :=
      ih (hA.colorSection true) (hB.colorSection false)
    have h₂ : eventWeight w D₂ ≤ eventWeight w A₀ * eventWeight w B₁ :=
      ih (hA.colorSection false) (hB.colorSection true)
    have hgap := mul_nonneg (sq_nonneg p)
      (mul_nonneg (sub_nonneg.mpr (eventWeight_mono hw ham))
        (sub_nonneg.mpr (eventWeight_mono hw hbm)))
    rw [colorWeight_eventSection, colorWeight_eventSection p A, colorWeight_eventSection p B]
    change p * eventWeight w (colorSection (disjointColorOccurrence A B) true) +
        (1-p) * eventWeight w (colorSection (disjointColorOccurrence A B) false) ≤
      (p * eventWeight w A₁ + (1-p) * eventWeight w A₀) *
      (p * eventWeight w B₁ + (1-p) * eventWeight w B₀)
    calc
      _ ≤ p * (eventWeight w D₁ + eventWeight w D₂ - eventWeight w D₀) +
          (1-p) * eventWeight w D₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hC₁ hp)
          (mul_le_mul_of_nonneg_left hC₀ (by linarith))
      _ = (1-2*p) * eventWeight w D₀ + p * eventWeight w D₁ + p * eventWeight w D₂ := by ring
      _ ≤ (1-2*p) * (eventWeight w A₀ * eventWeight w B₀) +
          p * (eventWeight w A₁ * eventWeight w B₀) +
          p * (eventWeight w A₀ * eventWeight w B₁) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (by linarith))
          (mul_le_mul_of_nonneg_left h₁ hp)) (mul_le_mul_of_nonneg_left h₂ hp)
      _ ≤ _ := by nlinarith only [hgap]

theorem finiteColorLaw_BK_as_weight {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1)
    (S : Set (α → Bool)) :
    (finiteColorLaw p).real S = eventWeight (colorWeight (p : ℝ)) S := by
  let h := colorWeight_nonneg (α := α) p.property.1 p.property.2
  rw [measureReal_def, finiteColorLaw_eq_atomic, atomicWeightMeasure_apply _ h,
    ENNReal.toReal_ofReal (eventWeight_nonneg h S)]

theorem finiteColorLaw_BK_half {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1)
    (hp : (p : ℝ) ≤ 1 / 2) {A B : Set (α → Bool)}
    (hA : IncreasingColors A) (hB : IncreasingColors B) :
    (finiteColorLaw p).real (disjointColorOccurrence A B) ≤
      (finiteColorLaw p).real A * (finiteColorLaw p).real B := by
  let j := Fintype.equivFin α
  let e : (Fin (Fintype.card α) → Bool) ≃ (α → Bool) := j.symm.arrowCongr (Equiv.refl Bool)
  have he (w : Fin (Fintype.card α) → Bool) (x : α) : e w x = w (j x) := rfl
  have hw : colorWeight (p : ℝ) ∘ e = colorWeight (p : ℝ) := by
    funext w
    change colorWeight (p : ℝ) (e w) = colorWeight (p : ℝ) w
    unfold colorWeight
    simp only [he]
    exact j.prod_comp (fun i => boolWeight (p : ℝ) (w i))
  have hi {S : Set (α → Bool)} (hS : IncreasingColors S) : IncreasingColors (e ⁻¹' S) := by
    intro a b hb h
    exact hS hb (fun x => h (j x))
  simp_rw [finiteColorLaw_BK_as_weight, ← eventWeight_preimage_equiv e, hw]
  change eventWeight _ ((fun (w : Fin (Fintype.card α) → Bool) x => w (j x)) ⁻¹' disjointColorOccurrence A B) ≤ _
  rw [disjointColorOccurrence_reindex j]
  exact colorWeight_disjointOccurrence_fin (p : ℝ) p.property.1 hp _ (hi hA) (hi hB)

#print axioms finiteColorLaw_BK_half

end KiwiLean.R404
