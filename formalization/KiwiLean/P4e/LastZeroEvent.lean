import KiwiLean.P4e.ResidualMap

/-! The latest zero as a measurable function of a path. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory
open scoped unitInterval
noncomputable section

def zeroTimes (f : Trajectory) : Set ℝ :=
  (fun t : I ↦ (t:ℝ)) '' {t : I | f t = 0}

/-- The empty supremum convention is zero. Continuous fractional Brownian
paths start at zero almost surely. -/
def lastZero (f : Trajectory) := sSup (zeroTimes f)

theorem compact_zeroTimes (f : Trajectory) : IsCompact (zeroTimes f) :=
  (isClosed_eq f.continuous continuous_const).isCompact.image continuous_subtype_val

theorem lastZero_nonneg (f : Trajectory) : 0 ≤ lastZero f := by
  apply Real.sSup_nonneg
  rintro _ ⟨t,_,rfl⟩
  exact t.2.1

theorem lastZero_le (f : Trajectory) : lastZero f ≤ 1 := by
  rcases (zeroTimes f).eq_empty_or_nonempty with h|h
  · simp [lastZero,h]
  · apply csSup_le h
    rintro _ ⟨t,_,rfl⟩
    exact t.2.2

theorem lastZero_ge_iff {a : ℝ} (ha : 0 < a) (f : Trajectory) :
    a ≤ lastZero f ↔ ∃ z : I, a ≤ (z:ℝ) ∧ f z = 0 := by
  constructor
  · intro h
    have hn : (zeroTimes f).Nonempty := by
      by_contra! h'
      simp only [lastZero,h',Real.sSup_empty] at h
      exact ha.not_ge h
    obtain ⟨t,ht,hte⟩ := (compact_zeroTimes f).sSup_mem hn
    exact ⟨t,h.trans hte.ge,ht⟩
  · rintro ⟨z,hz,hf⟩
    exact hz.trans <| le_csSup (compact_zeroTimes f).bddAbove ⟨z,hf,rfl⟩

@[fun_prop] theorem measurable_lastZero : Measurable lastZero := by
  apply measurable_of_Ici
  intro a
  rcases le_or_gt a 0 with ha|ha
  · rw [show lastZero ⁻¹' Ici a = univ by
      exact Set.eq_univ_of_forall (fun f ↦ ha.trans (lastZero_nonneg f))]
    exact MeasurableSet.univ
  let S := {p : Trajectory × I | a ≤ (p.2:ℝ) ∧ p.1 p.2 = 0}
  have hs : IsClosed S :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_eq continuous_eval continuous_const)
  have he : lastZero ⁻¹' Ici a = Prod.fst '' S := by
    ext f
    change a ≤ lastZero f ↔ _
    rw [lastZero_ge_iff ha]
    constructor
    · rintro ⟨t,h⟩
      exact ⟨(f,t),h,rfl⟩
    · rintro ⟨⟨g,t⟩,h,rfl⟩
      exact ⟨t,h⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hs).measurableSet

#print axioms lastZero_ge_iff
#print axioms measurable_lastZero
end
end KiwiLean.P4e
