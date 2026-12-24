import KiwiLean.P5e.ConeGame

/-! Uniform probability bounds for the finite stopped register. -/
namespace KiwiLean.P5e.Wedge.Game
open MeasureTheory
noncomputable section

variable {s ε : ℝ} {b : ℂ} (A : Game s ε b)

def radius (X : Trajectory) (n : ℕ) := 1/2 ≤ ‖A.reg.run X n‖

def favorable (X : Trajectory) (n : ℕ) := A.reg.run X n ∈ landing ∪ core ε

theorem favorable_meas (n : ℕ) : MeasurableSet {X | A.favorable X n} :=
  (landing_compact.measurableSet.union (core_compact ε).measurableSet).preimage (A.reg.run_meas n)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Trajectory} {N : ℕ} {h : ℝ}
    (G : GaussianMesh h N X μ)
include G

theorem mesh_upper : μ.real {ω | A.radius (X ω) N} ≤ 8*s^p := by
  let E := {ω | A.radius (X ω) N}
  have hm : MeasurableSet E :=
    measurableSet_le measurable_const (((A.reg.run_meas N).comp G.meas).norm)
  have he := A.u_price G
  have hh : μ.real E ≤ ∫ ω, 4*u (A.reg.run (X ω) N) ∂μ := by
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const _).indicator hm) (he.1.const_mul 4) fun ω ↦ ?_
    have hw := A.run_mem (X ω) N
    have hu := u_lower hw.2.le hw.1
    change E.indicator (fun _ ↦ (1:ℝ)) ω ≤ 4*u (A.reg.run (X ω) N)
    by_cases hz : ω ∈ E
    · rw [Set.indicator_of_mem hz]
      change 1/2 ≤ ‖A.reg.run (X ω) N‖ at hz
      linarith only [hu,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hz 2]
    · rw [Set.indicator_of_notMem hz]
      linarith only [hu,sq_nonneg ‖A.reg.run (X ω) N‖]
  rw [integral_const_mul] at hh
  exact hh.trans (by linarith only [he.2])

theorem mesh_lower (he : 0 < ε) (hs : ε ≤ s^p/4) :
    s^p/4 ≤ μ.real {ω | A.favorable (X ω) N} := by
  let E := {ω | A.favorable (X ω) N}
  have hm : MeasurableSet E := (A.favorable_meas N).preimage G.meas
  have hu := A.u_price G
  have hv := A.v_price G
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  have hh := integral_mono hv.1 ((hi.add (integrable_const ε)).add (hu.1.div_const 4))
  have hg (ω : Ω) : v (A.reg.run (X ω) N) ≤ E.indicator (fun _ ↦ (1:ℝ)) ω + ε +
      u (A.reg.run (X ω) N)/4 := by
    let z := A.reg.run (X ω) N
    have hz : z ∈ interior := A.run_mem (X ω) N
    have hz' := u_lower hz.2.le hz.1
    have hn : 0 ≤ u z := (sq_nonneg _).trans hz'
    change v z ≤ _ + u z/4
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      linarith only [v_le hz.2.le,hn,he]
    rw [Set.indicator_of_notMem hw]
    by_cases hx : ε ≤ v z
    · have h₁ : 1/2 < ‖z‖ := lt_of_not_ge fun h ↦ hw (Or.inr ⟨hx,h⟩)
      have h₂ : v z < 1/32 := lt_of_not_ge fun h ↦ hw (Or.inl ⟨h,hz.2.le⟩)
      linarith only [he,h₂,hz',pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h₁.le 2]
    · linarith only [hn,lt_of_not_ge hx]
  specialize hh hg
  rw [hv.2,integral_add' (hi.add (integrable_const ε)) (hu.1.div_const 4),
    integral_add' hi (integrable_const ε),integral_div,
    show (∫ x, E.indicator (fun _ ↦ (1:ℝ)) x ∂μ) = μ.real E from integral_indicator_one hm,
    integral_const,probReal_univ,one_smul] at hh
  change _ ≤ μ.real E
  linarith only [hh,hu.2,hs]

#print axioms mesh_upper
#print axioms mesh_lower
end
end KiwiLean.P5e.Wedge.Game