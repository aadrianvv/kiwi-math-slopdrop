import KiwiLean.P5a.LaunchSlots
import KiwiLean.P5a.LaunchEnvelope
import KiwiLean.P5a.CrossingLower
import KiwiLean.P5a.DualUniform
import KiwiLean.P5a.TinyWalk

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {F : ℕ → ℝ}

/-- Select a single coupling before the forest parameters are chosen.
The safety bound is uniform over all words and all word lengths. -/
theorem safe_coupling {ν : Measure ℝ} [IsProbabilityMeasure ν] {D : ℝ≥0∞}
    (hν : ν ≤ D • volume) (hD : D ≠ ∞)
    (hm : Moments ν) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ (π : Measure Proposal) (hπ : IsProbabilityMeasure π) (ε δ c C : ℝ),
      (∀ᵐ p ∂π, live p) ∧ singleLaw π = ν ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1/5 ∧
      0 < c ∧ 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∀ᶠ R in atTop, @SafeOffers π hπ ε δ K c C R := by
  have hac := Measure.absolutelyContinuous_of_le_smul hν
  have hz : ∀ᵐ x ∂ν, x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (hac (measure_singleton (0:ℝ)))
  obtain ⟨m,W,h,he,hW,hb⟩ := canonical_one_hit_coupling hm hz
  let π := biased (negPart ν) (posPart ν) m
  have : IsProbabilityMeasure π := h.probability
  have hp : ∀ᵐ p ∂π, live p := h.live_biased
  have hi : Integrable envelope π := canonical_envelope hm.second h
  have hA : (0:ℝ) < 2 := by norm_num
  obtain ⟨c,C,hc,hC,hu⟩ := free_windows hν hD hm.mean hv hA
  obtain ⟨ε,hε,hk⟩ := local_to_killed hA hc hC hW hu hb
  obtain ⟨δ,c',C',hδ,hδ',hc',hC',h₁⟩ :=
    offers_of_killed hp hε (by positivity : 0 < c/4) hC hk
  refine ⟨π,inferInstance,ε,δ,c',C',hp,he,hε,hδ,hδ',hc',hC',fun K hK => ?_⟩
  exact (h₁.and (controlled_launch hp hi hδ hK))

theorem scheme_of_sheet {ε δ K c C a d A L : ℝ}
    (hx : IID X μ) (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (he : singleLaw π = μ.map (X 0))
    (hc : 0 < c) (hC : 0 < C) (h : SafeOffers π ε δ K c C R)
    (r : Sheet R δ K (d*L) N (band ε R))
    (hl : a*L ≤ ∑ w, (r w).S.card * (1/2:ℝ)^N)
    (ht : Integrable (fun ω => (time R N ω : ℝ)) (source π))
    (ht' : (∫ ω, (time R N ω : ℝ) ∂source π) ≤ A*n) :
    Nonempty (Scheme (source π) X μ n L (c/2*a) (C*d) d A C) := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have law : IdentDistrib (output R N) (sample X) (source π) μ := by
    refine ⟨(output_meas R N).aemeasurable,hx.sample_meas.aemeasurable,?_⟩
    have hh : μ.map (sample X) = Measure.infinitePi (fun i => μ.map (X i)) :=
      hx.indep.map_fun_eq_infinitePi_map hx.meas
    rw [output_law hp hr,hh]
    exact congrArg Measure.infinitePi (funext fun i => he.trans (hx.law 0 i).map_eq)
  have hh := pooled_bounds hp hr hc hC h r
  refine ⟨⟨output R N,law,N,band ε R,h.1.1,(fun i => pooled r (N-1-i)),
    (fun _ _ _ _ => pooled_meas r _ _),time R N,ht,ht',?_,?_,
    (fun _ _ _ _ hlt _ => pooled_pair hp hr hc hC h r _ hlt),pooled_slots hp hr r⟩⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hh.1
  · rw [mul_assoc]
    exact hh.2

theorem schemes_of_rows (h : Rows F) (hx : CenteredWalk X μ)
    (hd : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ U : Set ℝ, MeasurableSet U →
      μ (X 0 ⁻¹' U) ≤ D * volume U) :
    HasSchemes X μ F := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hx.meas 0).aemeasurable).mpr inferInstance
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨hν,hm,hv⟩ := hx.bounded_law hd
  have hμ : Moments (μ.map (X 0)) := by
    refine ⟨?_,?_,hm⟩
    · exact (integrable_map_measure measurable_id.aestronglyMeasurable
        (hx.meas 0).aemeasurable).mpr (hx.square.integrable (by norm_num))
    · exact (integrable_map_measure (by fun_prop)
        (hx.meas 0).aemeasurable).mpr hx.square.integrable_sq
  obtain ⟨π,hπ,ε,δ,c,C,hp,he,hε,hδ,hδ',hc,hC,hs⟩ := safe_coupling hν hD hμ hv
  let : IsProbabilityMeasure π := hπ
  obtain ⟨R,K,a,d,A,hr,hK,ha,hd,hA,ho⟩ := h ε δ hε hδ hδ'
  obtain ⟨U,hU,hu⟩ := uniform_clock hp
  refine ⟨c/2*a,C*d,d,U*A,C,by positivity,by positivity,hd.le,hC.le,?_⟩
  filter_upwards [hr.eventually (eventually_ge_atTop 1),hr.eventually (hs K hK),ho]
    with n hn hs' hn'
  obtain ⟨hF,N,hscale,r,hl⟩ := hn'
  obtain ⟨ht,ht'⟩ := hu (R n) hn N
  refine ⟨hF,Tape,inferInstance,source π,inferInstance,scheme_of_sheet hx.toIID
    (one_pos.trans_le hn) hp he hc hC hs' r hl ht ?_⟩
  rw [mul_assoc]
  rw [mul_assoc] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_left hscale hU.le)

theorem bounded_schemes (h : Rows F) : BoundedSchemes F :=
  fun _ _ _ hx hd => schemes_of_rows h hx hd

end
end KiwiLean.P5a.Crossing.Dual.Launch