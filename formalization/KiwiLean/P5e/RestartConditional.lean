import KiwiLean.P5e.RestartRace
import KiwiLean.P5e.RestartComposition

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}


variable {τ : Path → ℝ≥0∞} {A : Set Path} {R : ℝ≥0}

theorem restart_window (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hR : 0 < R) {D : Set Piece} (hd : MeasurableSet D) :
    Law B (A ∩ (normWindow R ∘ fresh τ) ⁻¹' D) = Law B A * (B : Measure Piece) D := by
  rw [preimage_comp,restart hB ht ha (hd.preimage (normWindow_meas _)),
    ← Measure.map_apply (normWindow_meas _) hd,(normWindow_law hB hR).map_eq]

theorem restart_joint {E : Type*} [MeasurableSpace E] {g : Path → E}
    (hB : BrownianMesh X μ B) (ht : Stop τ) (ha : Decided τ A)
    (hR : 0 < R) (hg : Legal τ g) :
    ((Law B).restrict A).map (fun x => (g x,normWindow R (fresh τ x))) =
      (((Law B).restrict A).map g).prod (B : Measure Piece) := by
  have hm : Measurable (fun x => (g x,normWindow R (fresh τ x))) :=
    hg.1.prodMk ((normWindow_meas R).comp (fresh_meas ht))
  refine (Measure.prod_eq fun s t hs ht' => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht'),Measure.restrict_apply ((hs.prod ht').preimage hm),
    Measure.map_apply hg.1 hs,Measure.restrict_apply (hs.preimage hg.1)]
  have he : (fun x => (g x,normWindow R (fresh τ x))) ⁻¹' (s ×ˢ t) ∩ A =
      (A ∩ g ⁻¹' s) ∩ (normWindow R ∘ fresh τ) ⁻¹' t := by
    ext x
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  rw [he,inter_comm (g ⁻¹' s) A]
  exact restart_window hB ht (ha.test hg hs) hR ht'

/-- The tube in the new window can depend on the random position
at the stopping time, even on an event of non-unit probability. -/
theorem restart_lower {G : VectorD 2 → Set Piece} {p : ℝ}
    (hB : BrownianMesh X μ B) (ht : Stop τ) (ha : Decided τ A)
    (hR : 0 < R) (hG : MeasurableSet {z : VectorD 2 × Piece | z.2 ∈ G z.1})
    (hp : ∀ x ∈ A, p ≤ (B : Measure Piece).real (G (x (τ x).toNNReal))) :
    p * (Law B).real A ≤ (Law B).real
      {x | x ∈ A ∧ normWindow R (fresh τ x) ∈ G (x (τ x).toNNReal)} := by
  let g (x : Path) := x (τ x).toNNReal
  let S := {z : VectorD 2 × Piece | z.2 ∈ G z.1}
  let f (x : Path) := (g x,normWindow R (fresh τ x))
  have hg : Legal τ g := legal_position ht
  by_cases hn : 0 ≤ p
  · change p * (Law B A).toReal ≤ (Law B (A ∩ f ⁻¹' S)).toReal
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    rw [ENNReal.ofReal_mul hn,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact continuation_bound ha.1 hg.1 ((normWindow_meas R).comp (fresh_meas ht))
      hG (restart_joint hB ht ha hR hg)
      (fun x hx => ENNReal.ofReal_le_of_le_toReal (hp x hx))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn)
      measureReal_nonneg).trans measureReal_nonneg

#print axioms restart_lower


end
end KiwiLean.P5e.Restart
