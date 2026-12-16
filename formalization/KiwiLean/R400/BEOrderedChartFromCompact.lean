import KiwiLean.R400.BEFiniteFrontier
import KiwiLean.R400.BEJordanInputs
import KiwiLean.R400.BEActualRealOrder
import KiwiLean.R400.BEOrderedNormalization

namespace KiwiLean.R400.BEOrderedChartFromCompact
open Complex Set Function
open BECompactQuadrilateral BEJordanBoundary BEJordanInputs BEFiniteFrontier
open BEPerimeterCoordinate BEPerimeterSides BEActualRealOrder
open BEOrderedNormalization BECuspCharts ReflectedSlit
noncomputable section

/-- An actual compact chart of the BE domain determines the correct
finite prevertex order and the three side maps, with no supplied
orientation or separate circular boundary condition. -/
theorem exists_ordered_chart_full {f : ℂ → ℂ}
    (hc : ContinuousOn f closedUpper) (ha : AnalyticOnNhd ℂ f upperHalf)
    (hi : BijOn f upperHalf compactDomain)
    (hclosed : MapsTo f closedUpper (closure compactDomain \ {0}))
    (hreal : BijOn f {z : ℂ | z.im = 0} (frontier compactDomain \ {0})) :
    ∃ (b₀ b₁ b₂ : ℝ), b₀ < b₁ ∧ b₁ < b₂ ∧
      ∃ chart : OrderedChart b₀ b₁ b₂, chart.chart = undo ∘ f ∧
        chart.chart (b₁ : ℂ) = 1 ∧ chart.chart (b₂ : ℂ) = 2 ∧
        (∀ t : ℝ, b₁ < t → t < b₂ → 1 < (chart.chart (t:ℂ)).re ∧ (chart.chart (t:ℂ)).re < 2) ∧
        ∀ t : ℝ, b₁ ≤ t → t ≤ b₂ → (chart.chart (t : ℂ)).im = 0 := by
  let F : ℂ → ℂ := undo ∘ f
  have hn (z : ℂ) (hz : z ∈ closedUpper) : f z ≠ 0 :=
    (hclosed hz).2
  have hc' : ContinuousOn F closedUpper :=
    ((hc.inv₀ hn).sub continuousOn_const)
  have ha' : AnalyticOnNhd ℂ F upperHalf :=
    (ha.inv fun z hz => hn z (show 0 ≤ z.im from (show 0 < z.im from hz).le)).sub analyticOnNhd_const
  have hi' : MapsTo F upperHalf quadrilateral := by
    intro z hz
    obtain ⟨w, hw, eq⟩ := hi.1 hz
    change undo (f z) ∈ quadrilateral
    rw [← eq, undo_compactify]
    exact hw
  have hboundary (t : ℝ) : F (t : ℂ) ∈ finiteBoundary := by
    obtain ⟨h, e⟩ := hreal.1 (Complex.ofReal_im t)
    exact undo_in_boundary h e
  have hInj : Injective (fun t : ℝ => F (t : ℂ)) := by
    intro x y he
    have same := congrArg compactify he
    change compactify (undo (f (x : ℂ))) = compactify (undo (f (y : ℂ))) at same
    simp only [compactify_undo] at same
    exact Complex.ofReal_injective (hreal.2.1 (Complex.ofReal_im x) (Complex.ofReal_im y) same)
  have pre_mark {w : ℂ} (hw : compactify w ∈ frontier compactDomain)
      (hw0 : compactify w ≠ 0) : ∃ t : ℝ, F (t : ℂ) = w := by
    obtain ⟨z, hz, he⟩ := hreal.2.2 (show compactify w ∈ frontier compactDomain \ {0}
      from ⟨hw, hw0⟩)
    have ez : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · exact hz.symm
    exact ⟨z.re, by change undo (f (z.re : ℂ)) = w; rw [ez, he, undo_compactify]⟩
  have nz {w : ℂ} (hw : w.im = 0) : compactify w ≠ 0 := by
    apply inv_ne_zero
    intro e
    have p := congrArg Complex.im e
    simp [hw] at p
  obtain ⟨b₀, e₀⟩ := pre_mark (w := 0)
    (by simpa [compactify] using marked_finite_frontier.1) (nz (by simp))
  obtain ⟨b₁, e₁⟩ := pre_mark (w := 1) marked_finite_frontier.2.1 (nz (by simp))
  obtain ⟨b₂, e₂⟩ := pre_mark (w := 2) marked_finite_frontier.2.2 (nz (by norm_num))
  have mono := coordinate_strictMono hc' ha' hi' hboundary hInj e₁ e₂
  have c₀ : coordinate (F (b₀ : ℂ)) = 0 := by rw [e₀, coord_zero]
  have c₁ : coordinate (F (b₁ : ℂ)) = 1 := by rw [e₁, coord_one]
  have c₂ : coordinate (F (b₂ : ℂ)) = 2 := by rw [e₂, coord_two]
  have h₀ : b₀ < b₁ := mono.lt_iff_lt.mp (by rw [c₀, c₁]; norm_num)
  have h₁ : b₁ < b₂ := mono.lt_iff_lt.mp (by rw [c₁, c₂]; norm_num)
  refine ⟨b₀, b₁, b₂, h₀, h₁, ?_⟩
  refine ⟨{
    chart := F
    holomorphic := ha'
    interior := hi'
    continuous := hc'
    atLeftCusp := e₀
    left := ?_
    round := ?_
    right := ?_ }, rfl, e₁, e₂, ?_, ?_⟩
  · intro t ht
    apply coord_left_side (hboundary t)
    have h := mono ht
    change coordinate (F (t : ℂ)) < coordinate (F (b₀ : ℂ)) at h
    simpa only [c₀] using h
  · intro t h0 h1
    have v := mono h0
    have w := mono h1
    change coordinate (F (b₀ : ℂ)) < coordinate (F (t : ℂ)) at v
    change coordinate (F (t : ℂ)) < coordinate (F (b₁ : ℂ)) at w
    rw [c₀] at v
    rw [c₁] at w
    exact coord_round_side (hboundary t) v w
  · intro t ht
    apply coord_right_side (hboundary t)
    have h := mono ht
    change coordinate (F (b₂ : ℂ)) < coordinate (F (t : ℂ)) at h
    simpa only [c₂] using h
  · intro t lo hi
    have p := mono lo
    have q := mono hi
    change coordinate (F (b₁:ℂ)) < coordinate (F (t:ℂ)) at p
    change coordinate (F (t:ℂ)) < coordinate (F (b₂:ℂ)) at q
    rw [c₁] at p
    rw [c₂] at q
    change 1 < (F (t:ℂ)).re ∧ (F (t:ℂ)).re < 2
    rw [(coord_flat_side (hboundary t) p q).1]
    exact ⟨p,q⟩
  · intro t lo hi
    change (F (t:ℂ)).im = 0
    rcases lo.eq_or_lt with e | lt
    · rw [← e, e₁]; simp
    rcases hi.eq_or_lt with e | gt
    · rw [e, e₂]; norm_num
    have p := mono lt
    have q := mono gt
    change coordinate (F (b₁:ℂ)) < coordinate (F (t:ℂ)) at p
    change coordinate (F (t:ℂ)) < coordinate (F (b₂:ℂ)) at q
    rw [c₁] at p
    rw [c₂] at q
    exact (coord_flat_side (hboundary t) p q).2

theorem exists_ordered_chart_with_bottom {f : ℂ → ℂ}
    (hc : ContinuousOn f closedUpper) (ha : AnalyticOnNhd ℂ f upperHalf)
    (hi : BijOn f upperHalf compactDomain)
    (hclosed : MapsTo f closedUpper (closure compactDomain \ {0}))
    (hreal : BijOn f {z : ℂ | z.im = 0} (frontier compactDomain \ {0})) :
    ∃ (b₀ b₁ b₂ : ℝ), b₀ < b₁ ∧ b₁ < b₂ ∧
      ∃ chart : OrderedChart b₀ b₁ b₂, chart.chart = undo ∘ f ∧
        ∀ t : ℝ, b₁ ≤ t → t ≤ b₂ → (chart.chart (t : ℂ)).im = 0 := by
  obtain ⟨b₀, b₁, b₂, h₀, h₁, F, eq, _, _, _, bottom⟩ :=
    exists_ordered_chart_full hc ha hi hclosed hreal
  exact ⟨b₀, b₁, b₂, h₀, h₁, F, eq, bottom⟩

theorem exists_ordered_chart {f : ℂ → ℂ}
    (hc : ContinuousOn f closedUpper) (ha : AnalyticOnNhd ℂ f upperHalf)
    (hi : BijOn f upperHalf compactDomain)
    (hclosed : MapsTo f closedUpper (closure compactDomain \ {0}))
    (hreal : BijOn f {z : ℂ | z.im = 0} (frontier compactDomain \ {0})) :
    ∃ (b₀ b₁ b₂ : ℝ), b₀ < b₁ ∧ b₁ < b₂ ∧
      ∃ chart : OrderedChart b₀ b₁ b₂, chart.chart = undo ∘ f := by
  obtain ⟨b₀, b₁, b₂, h₀, h₁, F, eq, _⟩ :=
    exists_ordered_chart_with_bottom hc ha hi hclosed hreal
  exact ⟨b₀, b₁, b₂, h₀, h₁, F, eq⟩

end
end KiwiLean.R400.BEOrderedChartFromCompact
