import KiwiLean.P5e.ConeSurvivors
import KiwiLean.P5e.ConeRobust

/-! Conditional common geometry for all scales in the cone bonus argument.
No tube-support or survival theorem is inferred from geometric assumptions. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Metric Real Set Module KiwiLean.P5e.Squash
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

structure Corridor (K : Set E) (v : E) (p C₀ : ℝ) (μ : ℝ → Measure E) where
  x : E
  y : E
  z : E
  H : Set E
  c : ℝ
  η : ℝ
  δ : ℝ
  θ : ℝ
  D : ℝ
  x_face : x ∈ frontier K ∧ x ≠ 0
  y_face : y ∈ frontier K ∧ y ≠ 0
  compact : IsCompact H
  exterior : H ⊆ Kᶜ
  pos : 0 < c ∧ 0 < η ∧ 0 < δ ∧ 0 < θ ∧ 1 ≤ D
  caps : 32*C₀ < D*η
  reserve : ∀ k : ℝ, 1 ≤ k → c/k ≤ (μ ((D*k^(1/p))^2)).real H
  start : closedBall z (2*η) ⊆ H
  route : ∀ w ∈ H, ∀ t ∈ Icc (0:ℝ) 1, closedBall ((1-t) • w - t • v) δ ⊆ Kᶜ
  cross : ∀ w ∈ ({x,y} : Set E), w - θ • v ∈ H ∧ w + θ • v ∈ interior K ∧
    ∀ a ∈ Icc (-θ) θ, closedBall (w + a • v) (η/2) ⊆ closedBall w η
  insert : ∀ R : ℝ, D ≤ R → ∀ x' y' z' : E,
    ‖x' - R • x‖ ≤ R*η → ‖y' - R • y‖ ≤ R*η → ‖z' - R • z‖ ≤ 2*(R*η) →
    z' ∉ K ∧ y' + z' ∈ K ∧ x' - z' - v ∈ K

variable [ProperSpace E] [FiniteDimensional ℝ E] [OpensMeasurableSpace E]
    {ν : Measure E} [Measure.InnerRegularCompactLTTop ν] [IsFiniteMeasureOnCompacts ν]
    {μ : ℝ → Measure E} [∀ t, IsFiniteMeasure (μ t)] {K : Set E} {p L : ℝ} {v : E}

theorem KernelBounds.corridor (h : KernelBounds K ν μ L) (hk : Pointed K)
    (hd : 2 ≤ finrank ℝ E) (hv : v ∈ interior K) (hn : v ≠ 0)
    (hp : 0 < p) (hp' : p < 2) (he : ExitPower p (fun t ↦ (μ t).real univ))
    (C₀ : ℝ) (hC : 0 ≤ C₀) : Nonempty (Corridor K v p C₀ μ) := by
  obtain ⟨H,hH,hH',c,hc,hm⟩ := h.reserve hk.closed hp hp' he
  obtain ⟨x,y,z,hx,hx',hy,hy',hz,h₁,h₂⟩ := hk.corridor hd hv hn
  obtain ⟨η,hη,hi,ho⟩ := hk.tolerance hv hz
  let θ := (η/2)/‖v‖
  have hn' := norm_pos_iff.mpr hn
  have hθ : 0 < θ := by unfold θ; positivity
  let J := H ∪ closedBall z (2*η) ∪ {x-θ • v,y-θ • v}
  have hj : IsCompact J := (hH'.union (isCompact_closedBall _ _)).union
    (Set.finite_singleton _ |>.insert _).isCompact
  have hj' : J ⊆ Kᶜ := by
    rintro w ((hw|hw)|hw)
    · exact hH hw
    · exact ho hw
    · rcases (show w = x-θ • v ∨ w = y-θ • v by simpa using hw) with rfl|rfl
      · exact (hk.transverse hv hx hθ).1
      · exact (hk.transverse hv hy hθ).1
  obtain ⟨δ,hδ,hr⟩ := hk.uniform_waypoint hj hj' (interior_subset hv) hn
  let D := 1+(32*C₀+‖v‖)/η
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD' := zero_lt_one.trans_le hD
  have hDe : D*η = η+32*C₀+‖v‖ := by unfold D; rw [add_mul,div_mul_cancel₀ _ hη.ne']; ring
  refine ⟨⟨x,y,z,J,c/D^p,η,δ,θ,D,⟨hx,hx'⟩,⟨hy,hy'⟩,hj,hj',
    ⟨by positivity,hη,hδ,hθ,hD⟩,by linarith only [hDe,hη,hn'],?_,
    fun _ hw ↦ Or.inl (Or.inr hw),hr,?_,?_⟩⟩
  · intro k hK
    have hK' := zero_lt_one.trans_le hK
    have hs := hm (D*k^(1/p)) (one_le_mul_of_one_le_of_one_le hD (one_le_rpow hK (by positivity)))
    rw [mul_rpow hD'.le (by positivity),← rpow_mul hK'.le,one_div,inv_mul_cancel₀ hp.ne',
      rpow_one,div_mul_eq_div_div] at hs
    have he' : (μ ((D*k^(1/p))^2)).real H ≤ (μ ((D*k^(1/p))^2)).real J :=
      measureReal_mono (show H ⊆ J from fun _ hw ↦ Or.inl (Or.inl hw))
    rw [one_div] at he' ⊢
    exact hs.trans he'
  · intro w hw
    have hf : w ∈ frontier K := by
      rcases (show w = x ∨ w = y by simpa using hw) with rfl|rfl
      · exact hx
      · exact hy
    refine ⟨Or.inr ?_,(hk.transverse hv hf hθ).2,fun a ha u hu ↦ ?_⟩
    · rcases (show w = x ∨ w = y by simpa using hw) with rfl|rfl <;> simp
    · have ha' : dist (w + a • v) w ≤ η/2 := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
        exact (le_div_iff₀ hn').mp (abs_le.mpr ha : |a| ≤ θ)
      exact mem_closedBall.mpr ((dist_triangle _ _ _).trans
        ((add_le_add (mem_closedBall.mp hu) ha').trans_eq (by ring)))
  · intro R hR x' y' z' hx₀ hy₀ hz₀
    have hb := mul_le_mul_of_nonneg_right hR hη.le
    exact hk.robust hi ho h₁ h₂ (hD'.trans_le hR)
      (by linarith only [hDe,hη,hC,hb]) hx₀ hy₀ hz₀

#print axioms KernelBounds.corridor
end
end KiwiLean.P5e.Cone
