import KiwiLean.P6b.HalfEnvelope
import KiwiLean.P6b.IrrationalExtrema

/-! P6b §4: common strict separation at half phase and nonconvergence
of the two genuine normalized extension extrema. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a Deletion Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p : ℝ} {N : ℕ → ℕ}

theorem phase_half_extrema (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hN : Tendsto N atTop atTop)
    (hf : Tendsto (fun j ↦ Int.fract ((N j : ℝ)*smallMass t (cap p (N j))))
      atTop (𝓝 (1/2))) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ j in atTop,
      plusRatio t H p (N j) ≤ c ∧ 1/c ≤ minusRatio t H p (N j) := by
  obtain ⟨c,hc,hc',henv⟩ := phase_half_envelope h ht hl hu hN hf
  obtain ⟨hp,hp'⟩ := branch_range ht hl hu
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hN.eventually (movingB_pos H ht hl hu),henv,
    hN.eventually (attain h (sub_pos.mpr hp') (sub_lt_self _ hp) zero_lt_one),
    hN.eventually (attain h hp hp' zero_lt_one)] with j hj hB hE ha hb
  obtain ⟨c₁,e,hR,h₁,_⟩ := ha.1
  obtain ⟨c₂,f,hS,h₂,_⟩ := hb.2
  obtain ⟨hplus,hminus⟩ := envelope_extrema hj hE ⟨c₁,e,hR,h₁⟩ ⟨c₂,f,hS,h₂⟩
  refine ⟨(div_le_iff₀ hB).mpr hplus,?_⟩
  rw [minusRatio,div_le_iff₀ hc]
  linarith only [hminus]

/-- One strictly increasing sequence attains both constants, while a
second sequence stays uniformly on the other side of a fixed gap. -/
theorem irrational_separation (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hi : Irrational (smallMass t p)) :
    ∃ (M N : ℕ → ℕ) (c : ℝ), StrictMono M ∧ StrictMono N ∧ 0 < c ∧ c < 1 ∧
      Tendsto (plusRatio t H p ∘ M) atTop (𝓝 1) ∧
      Tendsto (minusRatio t H p ∘ M) atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, plusRatio t H p (N j) ≤ c ∧ 1/c ≤ minusRatio t H p (N j) := by
  obtain ⟨M,hM,hplus,hminus⟩ := (irrational_extremal_limits h ht hl hu hi).1
  obtain ⟨N,hN,hf⟩ := smallMass_phase_half ht hl hu hi
  obtain ⟨c,hc,hc',hev⟩ := phase_half_extrema h ht hl hu hN.tendsto_atTop hf
  exact ⟨M,N,c,hM,hN,hc,hc',hplus,hminus,hev⟩

theorem irrational_nonconvergence (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hi : Irrational (smallMass t p)) :
    (¬∃ z : ℝ, Tendsto (plusRatio t H p) atTop (𝓝 z)) ∧
    (¬∃ z : ℝ, Tendsto (minusRatio t H p) atTop (𝓝 z)) := by
  obtain ⟨M,N,c,hM,hN,hc,hc',hplus,hminus,hev⟩ := irrational_separation h ht hl hu hi
  constructor
  · rintro ⟨z,hz⟩
    have he : z = 1 := tendsto_nhds_unique (hz.comp hM.tendsto_atTop) hplus
    have hz' : z ≤ c := le_of_tendsto (hz.comp hN.tendsto_atTop) (hev.mono (fun _ q ↦ q.1))
    rw [he] at hz'
    exact hc'.not_ge hz'
  · rintro ⟨z,hz⟩
    have he : z = 1 := tendsto_nhds_unique (hz.comp hM.tendsto_atTop) hminus
    have hz' : 1/c ≤ z := ge_of_tendsto (hz.comp hN.tendsto_atTop) (hev.mono (fun _ q ↦ q.2))
    rw [he] at hz'
    exact ((one_lt_div hc).mpr hc').not_ge hz'

#print axioms phase_half_extrema
#print axioms irrational_separation
#print axioms irrational_nonconvergence
end
end KiwiLean.P6b.Extremes
