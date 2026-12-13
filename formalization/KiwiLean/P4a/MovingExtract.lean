import KiwiLean.P4a.MovingCountable
import KiwiLean.P4a.MovingPrice

/-! Extract only actually observed times, including empty windows.
The choice depends on the deterministic boundary and observation set,
never on the realized path. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory Filter
noncomputable section

structure Tests (s : ℝ) where
  ι : Type
  [countable : Countable ι]
  q : ι → ℝ
  b : ι → ℝ
  times : ∀ i, q i ∈ Icc 0 s

attribute [instance] Tests.countable

def testSubset (A : Set ℝ) (B : ℝ → ℝ) (m s : ℝ) : Set ℝ :=
  (countable_tests (A ∩ Icc m (m+s)) B).choose

theorem testSubset_spec (A : Set ℝ) (B : ℝ → ℝ) (m s : ℝ) :
    testSubset A B m s ⊆ A ∩ Icc m (m+s) ∧ (testSubset A B m s).Countable ∧
    ∀ f : ℝ → ℝ, Continuous f →
      ((∀ t ∈ A ∩ Icc m (m+s), f t ≤ B t) ↔ ∀ t ∈ testSubset A B m s, f t ≤ B t) :=
  (countable_tests (A ∩ Icc m (m+s)) B).choose_spec

def extract (A : Set ℝ) (B : ℝ → ℝ) (m s : ℝ) : Tests s where
  ι := ↥(testSubset A B m s)
  countable := (testSubset_spec A B m s).2.1.to_subtype
  q i := i.val - m
  b i := B i.val
  times i := by
    have h := ((testSubset_spec A B m s).1 i.property).2
    exact ⟨sub_nonneg.mpr h.1,sub_le_iff_le_add.mpr (h.2.trans_eq (add_comm _ _))⟩

def unitTests (A : Set ℝ) (B : ℝ → ℝ) (j : ℕ) := extract A B j 1

variable {Ω S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Z : ℝ → Ω → S} {g : S → ℝ}

theorem extract_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t) (A : Set ℝ) (B : ℝ → ℝ) (m s : ℝ) :
    actual X (A ∩ Icc m (m+s)) B =ᵐ[P]
      block Z g (extract A B m s).q (extract A B m s).b m := by
  let U := testSubset A B m s
  let _ : Countable U := (testSubset_spec A B m s).2.1.to_subtype
  filter_upwards [hc,ae_all_iff.mpr (fun i : U ↦ he i)] with ω hω h'
  apply propext
  refine ((testSubset_spec A B m s).2.2 _ hω).trans ?_
  change (∀ t ∈ U, X t ω ≤ B t) ↔ ∀ i : U, g (Z (m + ((i:ℝ)-m)) ω) ≤ B i
  simp only [Subtype.forall,add_sub_cancel]
  exact ⟨fun h t ht ↦ by rw [← show X t ω = g (Z t ω) from h' ⟨t,ht⟩]; exact h t ht,
    fun h t ht ↦ by rw [show X t ω = g (Z t ω) from h' ⟨t,ht⟩]; exact h t ht⟩

omit [MeasurableSpace Ω] in
theorem actual_split (X : ℝ → Ω → ℝ) (A : Set ℝ) (B : ℝ → ℝ) (m : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    actual X (A ∩ Icc m (m+s+t)) B =
      actual X (A ∩ Icc m (m+s)) B ∩ actual X (A ∩ Icc (m+s) (m+s+t)) B := by
  ext ω
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x ⟨hx.1,hx.2.1,hx.2.2.trans (le_add_of_nonneg_right ht)⟩,
      fun x hx ↦ h x ⟨hx.1,(le_add_of_nonneg_right hs).trans hx.2.1,hx.2.2⟩⟩
  rintro ⟨h,h'⟩ x hx
  rcases le_total x (m+s) with hl | hr
  · exact h x ⟨hx.1,hx.2.1,hl⟩
  exact h' x ⟨hx.1,hr,hx.2.2⟩

#print axioms extract_eq
#print axioms actual_split
end
end KiwiLean.P4a.Moving
