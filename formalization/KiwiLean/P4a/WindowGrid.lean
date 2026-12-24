import KiwiLean.P4a.MarkovWindow
import Mathlib.Topology.Algebra.Order.Archimedean

/-! A uniform countable test grid, including both endpoints at every
positive duration. Continuity of a modification is enough for exact
concatenation modulo null sets. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
noncomputable section

def grid (t : ℝ) (i : ℚ) := min t (max 0 (i:ℝ))

variable {s a b t : ℝ}

theorem grid_mem (ht : 0 ≤ t) (i : ℚ) : grid t i ∈ Icc 0 t :=
  ⟨le_min ht (le_max_left _ _),min_le_left _ _⟩

theorem grid_zero (ht : 0 ≤ t) : grid t 0 = 0 := by simp [grid,ht]

theorem grid_end (t : ℝ) : ∃ i, grid t i = t := by
  obtain ⟨i,hi⟩ := exists_rat_gt t
  exact ⟨i,min_eq_left (hi.le.trans (le_max_right _ _))⟩

theorem grid_dense (_ht : 0 ≤ t) : Icc 0 t ⊆ closure (range (grid t)) := by
  intro x hx
  let f (z : ℝ) := min t (max 0 z)
  have he : f x = x := by simp [f,hx.1,hx.2]
  rw [← he]
  exact Rat.denseRange_cast.induction_on (p := fun z : ℝ ↦ f z ∈ closure (range (grid t))) x
    (isClosed_closure.preimage (show Continuous f by unfold f; fun_prop))
    (fun i ↦ subset_closure (show grid t i ∈ range (grid t) from ⟨i,rfl⟩))

theorem grid_test (ht : 0 ≤ t) {Y : ℝ → ℝ} (hc : Continuous Y) :
    (∀ i, Y (grid t i) ≤ 0) ↔ ∀ x ∈ Icc 0 t, Y x ≤ 0 := by
  refine ⟨fun h x hx ↦ ?_,fun h i ↦ h _ (grid_mem ht i)⟩
  have he : range (grid t) ⊆ {x | Y x ≤ 0} := by
    rintro _ ⟨i,rfl⟩
    exact h i
  exact closure_minimal he (isClosed_le hc continuous_const) (grid_dense ht hx)

variable {Ω S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → S} {g : S → ℝ} {Y : ℝ → Ω → ℝ}

theorem window_grid (he : ∀ s, Y s =ᵐ[P] g ∘ Z s)
    (hc : ∀ ω, Continuous (fun t ↦ Y t ω)) (s : ℝ) (ht : 0 ≤ t) :
    window Z g (grid t) s =ᵐ[P] {ω | ∀ x ∈ Icc 0 t, Y (s+x) ω ≤ 0} := by
  refine (window_eq he _ s).trans (Eventually.of_forall fun ω ↦ ?_)
  exact propext (grid_test ht (Y := fun x ↦ Y (s+x) ω)
    ((hc ω).comp (continuous_const.add continuous_id)))

theorem window_add (he : ∀ s, Y s =ᵐ[P] g ∘ Z s)
    (hc : ∀ ω, Continuous (fun t ↦ Y t ω)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    window Z g (grid (a+b)) 0 =ᵐ[P] window Z g (grid a) 0 ∩ window Z g (grid b) a := by
  filter_upwards [window_grid he hc 0 (add_nonneg ha hb),window_grid he hc 0 ha,
    window_grid he hc a hb] with ω h₁ h₂ h₃
  change (ω ∈ window Z g (grid (a+b)) 0) = (ω ∈ window Z g (grid a) 0 ∧ ω ∈ window Z g (grid b) a)
  rw [h₁,h₂,h₃]
  simp only [mem_Icc,zero_add]
  apply propext
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x ⟨hx.1,hx.2.trans (le_add_of_nonneg_right hb)⟩,
      fun x hx ↦ h (a+x) ⟨add_nonneg ha hx.1,add_le_add_right hx.2 _⟩⟩
  rintro ⟨h,h'⟩ x hx
  rcases le_total x a with hxa|hax
  · exact h x ⟨hx.1,hxa⟩
  simpa only [add_sub_cancel] using h' (x-a) ⟨sub_nonneg.mpr hax,by linarith [hx.2]⟩

#print axioms grid_dense
#print axioms window_add
end
end KiwiLean.P4a
