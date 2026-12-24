import KiwiLean.P4a.PerronPair

/-! Spectral input from the killed semigroup. All conditions concern
concrete operators and one subsolution, never any spectral data. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}

structure Flow (T : ℝ → Op μ) : Prop where
  compose : ∀ s t : ℝ, 0 < s → 0 < t → T (s+t) = (T s).comp (T t)
  bound : ∀ s, 0 < s → ‖T s‖ ≤ 1
  improve : ∀ s, 0 < s → Improving (T s)
  compact : IsCompactOperator (T 1)
  dual : ∃ U : Op μ, IsCompactOperator U ∧ Improving U ∧
    ∀ x y, ⟪U y,x⟫ = ⟪y,T 1 x⟫
  minor : ∃ f : V μ, 0 ≤ f ∧ f ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ c • f ≤ T 1 f

variable {T : ℝ → Op μ} {q : ℝ} {f g : V μ}

theorem Flow.principal (h : Flow T) :
    ∃ (q : ℝ) (f g : V μ), Principal (T 1) q f g := by
  obtain ⟨U,hc,hi,hu⟩ := h.dual
  obtain ⟨x,hx,hx',c,hc',hle⟩ := h.minor
  exact Perron.principal (h.improve 1 zero_lt_one) hi h.compact hc hu hx hx' hc' hle

theorem Flow.apply_add (h : Flow T) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : V μ) :
    T (s+t) x = T s (T t x) := by
  rw [h.compose s t hs ht]
  rfl

theorem Flow.norm_le (h : Flow T) {s : ℝ} (hs : 0 < s) (x : V μ) :
    ‖T s x‖ ≤ ‖x‖ :=
  ((T s).le_opNorm x).trans ((mul_le_mul_of_nonneg_right (h.bound s hs)
    (norm_nonneg x)).trans_eq (one_mul _))

#print axioms Flow.principal
end
end KiwiLean.P4a.Perron
