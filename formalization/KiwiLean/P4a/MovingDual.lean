import KiwiLean.P4a.MovingReadback

/-! Exact left eigenprice for the reference final interval, including
the point window. No unrestricted transition density at time zero. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Measure Set Real
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {D : Set E}
    [IsProbabilityMeasure μ] {Z : ℝ → Ω → E} {g : E → ℝ}
    {v : Lp ℝ 2 (μ.restrict D)}

omit [IsProbabilityMeasure μ] in
lemma left_projects (hd : MeasurableSet D)
    {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {z : Lp ℝ 2 μ}
    (hL : ∀ w, L w = ⟪extend hd v,w⟫ • z) (u : Lp ℝ 2 μ) :
    L u = L (project hd u) := by
  rw [hL,hL,adjoint_project]

omit [IsProbabilityMeasure μ] in
lemma factor_action (U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f w x : Lp ℝ 2 μ) :
    (U * (innerSL ℝ w).smulRight f) x = ⟪w,x⟫ • U f := by
  change U (⟪w,x⟫ • f) = _
  rw [map_smul]

omit [IsProbabilityMeasure μ] in
lemma left_value {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {g z x u : Lp ℝ 2 μ} {r : ℝ}
    (hL : ∀ w, L w = ⟪g,w⟫ • z) (h : ⟪g,x⟫ = r * ⟪g,u⟫) :
    L x = r • L u := by rw [hL,h,hL,mul_smul]

variable [IsFiniteMeasure P]

theorem terminal_restricted {F G : Ω → E} {A : Set Ω} {K : E × E → ℝ}
    (hf : Measurable F) (hl : P.map F = μ) (hG : Measurable G)
    (hd : MeasurableSet D) (hm : Measurable K)
    (hk : MemLp K 2 ((μ.restrict D).prod (μ.restrict D)))
    (hn : ∀ᵐ x ∂(μ.restrict D).prod (μ.restrict D), 0 ≤ K x)
    (hp : traceLaw P (fun ω ↦ (F ω,G ω)) A =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun x ↦ ENNReal.ofReal (K x))) :
    terminal hf hl A = inflate hd (kernelOp (μ.restrict D) K) (terminalOne μ) := by
  rw [← extend_kernel hd hk]
  rw [Measure.prod_restrict] at hk hn hp
  apply terminal_kernel hf hl hG (hm.indicator (hd.prod hd))
    ((memLp_indicator_iff_restrict (hd.prod hd).nullMeasurableSet).mpr hk)
  · filter_upwards [(ae_restrict_iff' (hd.prod hd)).mp hn] with p hx
    by_cases h : p ∈ D ×ˢ D
    · rw [indicator_of_mem h]; exact hx h
    rw [indicator_of_notMem h]
  rw [hp,← withDensity_indicator (hd.prod hd)]
  congr 1
  funext x
  by_cases hx : x ∈ D ×ˢ D
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.ofReal_zero]

theorem terminal_dual
    (hz : ∀ s, Measurable (Z s)) (hl : P.map (Z 0) = μ) (hg : Measurable g)
    (h₀ : ∀ᵐ ω ∂P, g (Z 0 ω) ≠ 0)
    (hd : MeasurableSet D) (he : D = {x | g x < 0})
    {K : ℝ → E × E → ℝ} (hm : ∀ s > 0, Measurable (K s))
    (hk : ∀ s > 0, MemLp (K s) 2 ((μ.restrict D).prod (μ.restrict D)))
    (hn : ∀ s > 0, ∀ᵐ x ∂(μ.restrict D).prod (μ.restrict D), 0 ≤ K s x)
    (hp : ∀ s > 0, (P.restrict (window Z g (grid s) 0)).map (fun ω ↦ (Z 0 ω,Z s ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun x ↦ ENNReal.ofReal (K s x)))
    {θ : ℝ} (h : ∀ s > 0, ∀ x, ⟪v,kernelOp (μ.restrict D) (K s) x⟫ = exp (-θ*s)*⟪v,x⟫)
    {s : ℝ} (hs : 0 ≤ s) :
    ⟪extend hd v, terminal (hz 0) hl (window Z g (grid s) 0)⟫ =
      exp (-θ*s)*⟪extend hd v,terminalOne μ⟫ := by
  rcases hs.eq_or_lt with rfl|hs
  · subst D
    rw [terminal_zero _ _ hg h₀,adjoint_project,mul_zero,exp_zero,one_mul]
  rw [terminal_restricted (hz 0) hl (hz s) hd (hm s hs) (hk s hs) (hn s hs) (hp s hs)]
  exact adjoint_inflate hd (h s hs) _

#print axioms factor_action
#print axioms terminal_restricted
#print axioms terminal_dual
end
end KiwiLean.P4a.Moving
