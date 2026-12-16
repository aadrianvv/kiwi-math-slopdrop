import KiwiLean.R403SplitWindows

/-!
# R403 Part II §3: the half-space estimate from column covariance

All constants are independent of row size, the action, the direction and
the threshold. Strict half-spaces suffice; closed ones are complements
in the opposite direction. No projection onto the zero mode is omitted.
-/
open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Cotlar

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {C : ColumnSystem F H} {U : ℝ → H →L[ℂ] H} {V : ℝ → F →L[ℂ] F} {Q : H →L[ℂ] H}

theorem Coaction.window_crossed (h : Coaction C U V)
    (sep : C.Separates) {R : ℝ} (hr : 2 ≤ R)
    {k l g : ℝ → ℂ} (hk : Window k (upper R)) (hl : Window l (lower R))
    (hg : Window g (upper (4*R)))
    {ι : Type*} [Fintype ι] (r q p : C.Row ι)
    (hp : ∀ i, p.a i = smooth U k (r.a i)) (hq : ∀ i, q.a i = smooth U l (r.a i))
    (hm : ∀ x, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = ⟪x,U t x⟫) :
    RCLike.re ⟪q.gram p,p.gram q⟫ = 0 := by
  have hh : 0 < 1 / R := one_div_pos.mpr (by linarith)
  have he : ⟪q.gram p,p.gram q⟫ = 0 := by
    refine h.crossed sep (S := Icc (-(2*R)) (-(1/R))) (T := Icc (1/R) (2*R))
      (D := Icc (1/R) (4*R)) (E := Iio 0) measurableSet_Icc ?_
      measurableSet_Iio ?_ hg.kernel ?_ ?_ q p ?_ ?_
    · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
      constructor <;> linarith
    · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
      change y-x < 0
      linarith
    · intro x hx; rw [hg.value, upper_separator hr hx, Complex.ofReal_one]
    · intro x hx; rw [hg.value, upper, ite_eq_right (not_lt.mpr (le_of_lt hx)), Complex.ofReal_zero]
    · intro i y; rw [hq]
      exact h.outer.smooth_band hl (lower_band hr) hm _ _
    · intro i y; rw [hp]
      exact h.outer.smooth_band hk (upper_band hr) hm _ _
  rw [he,map_zero]

omit [SeparableSpace H] in
theorem Coaction.cost_combined (h : Coaction C U V)
    (s : C.Seeds) (add : C.Additive) {k l : ℝ → ℂ} (hk : Integrable k) (hl : Integrable l)
    {ι : Type*} [Fintype ι] (r q p : C.Row ι)
    (hp : ∀ i, p.a i = smooth U k (r.a i)) (hq : ∀ i, q.a i = smooth U l (r.a i)) :
    (p.plus q add).cost ≤ (∫ t, ‖(k+l) t‖) * r.cost := by
  apply h.cost_smooth s (hk.add hl) r
  intro i
  change p.a i + q.a i = _
  rw [hp,hq]
  simp only [smooth, Pi.add_apply, add_smul,
    integral_add (h.outer.integrable hk _) (h.outer.integrable hl _)]

/-- A common dilation bound for every system enjoying (7). No
half-space or Gram estimate is assumed in the input data. -/
theorem uniform_halfline :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ {C : ColumnSystem F H} {U : ℝ → H →L[ℂ] H} {V : ℝ → F →L[ℂ] F} {Q : H →L[ℂ] H},
      Coaction C U V → C.Seeds → C.Additive → C.Integrates → C.Separates →
      Cut U Q (Ioi 0) → IsIdempotentElem Q → C.Propagates Q d := by
  obtain ⟨b,hb,hb'⟩ := split_windows
  refine ⟨2*b, by positivity, ?_⟩
  intro C U V Q h s add av sep hm hid
  have hr (n : ℕ) : (2 : ℝ) ≤ n+2 := by simp
  choose k l hk hl hcost using fun n ↦ hb' _ (hr n)
  apply ColumnSystem.propagates_of_splits s add hb
  intro ι _ r
  choose p hp using fun n ↦ h.smooth_row av (hk n).kernel r
  choose q hq using fun n ↦ h.smooth_row av (hl n).kernel r
  refine ⟨p,q,?_,?_,?_⟩
  · intro n
    obtain ⟨g,_,hg,_⟩ := hb' (4*(n+2)) (by have := hr n; linarith)
    apply h.window_crossed sep (hr n) (hk n) (hl n) hg r (q n) (p n) (hp n) (hq n)
    intro x
    obtain ⟨μ,hμ,_,hc⟩ := hm x
    exact ⟨μ,hμ,hc⟩
  · intro n
    exact (h.cost_combined s add (hk n).kernel (hl n).kernel r (q n) (p n) (hp n) (hq n)).trans
      (mul_le_mul_of_nonneg_right (hcost n) r.cost_nonneg)
  · intro i
    simp_rw [hp]
    exact h.outer.strong_limit hk measurableSet_Ioi upper_limit hm hid _

#print axioms uniform_halfline
end KiwiLean.R403.Cotlar
