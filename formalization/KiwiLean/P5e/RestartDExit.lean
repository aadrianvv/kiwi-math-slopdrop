import KiwiLean.P5e.RestartDIID
import KiwiLean.P5e.RestartDCone

namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

/-- Finiteness is a consequence, not a prior assumption, of the exit tail.
This is what licenses real durations in the regeneration argument. -/
theorem power_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {τ : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (he : Cone.ExitPower p (fun t => P.real {x | ENNReal.ofReal t < τ x})) :
    (∀ᵐ x ∂P, τ x ≠ ∞) ∧ Cone.ExitPower p (fun t => P.real {x | t < (τ x).toReal}) := by
  obtain ⟨c,hc,C,hC,hb⟩ := he
  have hf : ∀ᵐ x ∂P, τ x ≠ ∞ := by
    let U := {x | τ x = ∞}
    have hz : P.real U ≤ 0 := by
      by_contra! h
      have ht := tendsto_rpow_atTop (by positivity : 0 < p/2)
      obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and
        (ht.eventually (eventually_gt_atTop (C/P.real U)))).exists
      have hh : P.real U ≤ P.real {x | ENNReal.ofReal t < τ x} := by
        refine measureReal_mono ?_ (measure_ne_top P _)
        intro x hx
        change ENNReal.ofReal t < τ x
        rw [show τ x = ∞ from hx]
        exact ENNReal.ofReal_lt_top
      have ht' := zero_lt_one.trans_le ht
      exact ((div_lt_iff₀ h).mp hu).not_ge ((mul_le_mul_of_nonneg_left hh
        (Real.rpow_nonneg ht'.le (p/2))).trans (hb t ht).2)
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top P U)).mp (le_antisymm hz measureReal_nonneg)
  refine ⟨hf,c,hc,C,hC,fun t ht => ?_⟩
  have hh : {x | ENNReal.ofReal t < τ x} =ᵐ[P] {x | t < (τ x).toReal} := by
    filter_upwards [hf] with x hx
    exact propext (ENNReal.ofReal_lt_iff_lt_toReal (zero_le_one.trans ht) hx)
  dsimp only
  rw [← measureReal_congr hh]
  exact hb t ht

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}
    {F : Set (VectorD d)} {p : ℝ}

theorem hit_marks (hB : BrownianMesh X μ B) (hF : IsClosed F) (h0 : (0 : VectorD d) ∉ F)
    (hf : ∀ᵐ x ∂Law B, hit F x ≠ ∞) :
    ∀ᵐ x ∂Law B, StrictMono (clock (hit F) x) ∧
      ∀ i, x (clock (hit F) x (i+1)) - x (clock (hit F) x i) ∈ F := by
  let τ := hit F
  have hall : ∀ᵐ x ∂Law B, ∀ i : ℕ, τ ((fresh τ)^[i] x) ≠ ∞ ∧ ((fresh τ)^[i] x) 0 = 0 :=
    ae_all_iff.mpr fun i => ((fresh_preserves hB (hit_stop hF) hf).iterate i).quasiMeasurePreserving.ae
      (hf.and (starts B))
  filter_upwards [starts B,hall] with x hx hh
  have hm (i : ℕ) : 0 < (parts τ i x).1 ∧ (parts τ i x).2 (parts τ i x).1 ∈ F := by
    have hu := hit_mem hF (x := (fresh τ)^[i] x) (hh i).1
    constructor
    · change 0 < (hit F ((fresh τ)^[i] x)).toNNReal
      by_contra! hle
      have he := le_antisymm hle (show 0 ≤ _ from bot_le)
      rw [he,(hh i).2] at hu
      exact h0 hu
    · change clip ((fresh τ)^[i] x) (parts τ i x).1 (parts τ i x).1 ∈ F
      rw [clip_apply,min_self]
      exact hu
  constructor
  · exact strictMono_nat_of_lt_succ fun i => by
      rw [clock_succ]
      exact lt_add_of_pos_right _ (hm i).1
  · intro i
    have hu := (hm i).2
    rw [parts_path τ x hx,min_self,← clock_succ] at hu
    exact hu

/-- All marks are independent, not their two coordinates within one mark. -/
structure Renewals (B : ProbabilityMeasure (Piece d)) (F : Set (VectorD d)) (p : ℝ) : Prop where
  stop : Stop (hit F)
  finite : ∀ᵐ x ∂Law B, hit F x ≠ ∞
  tail : Cone.ExitPower p (fun t => (Law B).real {x | t < (hit F x).toReal})
  indep : iIndepFun (parts (hit F)) (Law B)
  law : ∀ i, IdentDistrib (parts (hit F) i) (parts (hit F) 0) (Law B) (Law B)
  visits : ∀ᵐ x ∂Law B, StrictMono (clock (hit F) x) ∧
    ∀ i, x (clock (hit F) x (i+1)) - x (clock (hit F) x i) ∈ F

theorem power_marks (hB : BrownianMesh X μ B) (hF : IsClosed F) (hp : 0 < p)
    (he : Cone.ExitPower p (fun t => (Law B).real {x | ENNReal.ofReal t < hit F x})) :
    Renewals B F p := by
  obtain ⟨hf,ht⟩ := power_finite hp he
  have h0 : (0 : VectorD d) ∉ F := by
    obtain ⟨c,hc,_,_,hb⟩ := he
    have hs : (Law B).real {x | ENNReal.ofReal 1 < hit F x} ≠ 0 := by
      intro hh
      have hu := (hb 1 le_rfl).1
      dsimp only at hu
      rw [hh,mul_zero] at hu
      exact hc.not_ge hu
    obtain ⟨x,hx,hx₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((measureReal_ne_zero_iff (measure_ne_top (Law B) _)).mp hs) (ae_restrict_of_ae (starts B))
    intro hz
    have hu : hit F x ≤ ((0 : ℝ≥0) : ℝ≥0∞) :=
      hit_le (x := x) (t := 0) (by rw [hx₀]; exact hz)
    exact (not_le_of_gt hx) (hu.trans bot_le)
  exact ⟨hit_stop hF,hf,ht,parts_iid hB (hit_stop hF) hf,
    parts_law hB (hit_stop hF) hf,hit_marks hB hF h0 hf⟩

theorem cone_marks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hB : BrownianMesh X μ B) (T : VectorD d →L[ℝ] E) (v : E)
    {K : Set E} (hK : IsClosed K) (hp : 0 < p)
    (he : Cone.ExitPower p (fun t => (Law B).real (survives T v K t))) :
    Renewals B (target T v K) p :=
  power_marks hB (target_closed T v hK) hp he

#print axioms cone_marks

end
end KiwiLean.P5e.RestartD
