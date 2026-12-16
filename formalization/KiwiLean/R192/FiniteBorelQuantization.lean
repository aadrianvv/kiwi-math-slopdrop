import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Finite Borel approximations to the identity on compact metric spaces

Choose a finite ball cover and assign each point to the first covering center.
The resulting directions lie on the original sphere, not just near it. -/
namespace KiwiLean.R192.FiniteBorelQuantization
open Set Metric
noncomputable section

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The default point is only used outside the given finite ball cover. -/
theorem exists_selector (a₀ : X) (ε : ℝ) (s : Finset X) :
    ∃ f : X → X, Measurable f ∧
      (∀ x, f x = a₀ ∨ f x ∈ s) ∧
      ∀ x, (∃ a ∈ s, x ∈ ball a ε) → x ∈ ball (f x) ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => a₀, measurable_const, fun _ => Or.inl rfl, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨g, hgm, hgr, hgd⟩ := ih
      refine ⟨(ball a ε).piecewise (fun _ => a) g,
        Measurable.piecewise (isOpen_ball : IsOpen (ball a ε)).measurableSet measurable_const hgm, ?_, ?_⟩
      · intro x
        by_cases h : x ∈ ball a ε
        · simp [piecewise_eq_of_mem (ball a ε) _ _ h]
        · rcases hgr x with e | hs
          · exact Or.inl (by simpa [piecewise_eq_of_notMem (ball a ε) _ _ h] using e)
          · exact Or.inr (by simpa [piecewise_eq_of_notMem (ball a ε) _ _ h] using
              (Finset.mem_insert_of_mem hs : g x ∈ insert a s))
      · rintro x ⟨b, hb, hxb⟩
        by_cases h : x ∈ ball a ε
        · simpa only [piecewise_eq_of_mem (ball a ε) _ _ h] using h
        · rw [piecewise_eq_of_notMem (ball a ε) _ _ h]
          exact hgd x ⟨b, (Finset.mem_insert.mp hb).resolve_left
            (fun e => h (e ▸ hxb)), hxb⟩

theorem exists_finite_borel_approximation [CompactSpace X] [Nonempty X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → X, Measurable f ∧ (Set.range f).Finite ∧ ∀ x, dist x (f x) < ε := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ : IsCompact (univ : Set X)).finite_cover_balls hε
  obtain ⟨a₀⟩ := ‹Nonempty X›
  obtain ⟨f, hfm, hfr, hfd⟩ := exists_selector a₀ ε hs.toFinset
  refine ⟨f, hfm, (hs.insert a₀).subset ?_, ?_⟩
  · rintro a ⟨x, rfl⟩
    simpa [Set.mem_insert_iff, hs.mem_toFinset] using hfr x
  · intro x
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (Set.mem_univ x))
    obtain ⟨has, hxa⟩ := mem_iUnion.mp ha
    exact hfd x ⟨a, hs.mem_toFinset.mpr has, hxa⟩

end
end KiwiLean.R192.FiniteBorelQuantization
