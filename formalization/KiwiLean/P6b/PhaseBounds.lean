import KiwiLean.P6b.FloorPhase
import KiwiLean.P6b.ExtremalScale

/-! Feed the phase of the floor construction into the two actual
extension extrema. At zero phase the two sharp one-sided limits are
attained along the very same subsequence. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.FloorParts Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p γ : ℝ} {N : ℕ → ℕ}

theorem phase_bounds (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hN : Tendsto N atTop atTop)
    (hf : Tendsto (fun j ↦ Int.fract ((N j:ℝ) * largeMass t (cap p (N j)))) atTop (𝓝 γ))
    {ε : ℝ} (hε : 0 < ε) :
    let r := (smallMass t p / largeMass t p)^((t:ℝ)*γ)
    ∀ᶠ j in atTop, r-ε ≤ plusRatio t H p (N j) ∧ minusRatio t H p (N j) ≤ r⁻¹+ε := by
  intro r
  let u := fun n ↦ largeMass t (cap p n)
  let v := fun n ↦ smallMass t (cap p n)
  have hc := cap_tendsto p
  have ha : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
  have hb : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have ha' : Tendsto u atTop (𝓝 (largeMass t p)) := (ha.tendsto p).comp hc
  have hb' : Tendsto v atTop (𝓝 (smallMass t p)) := (hb.tendsto p).comp hc
  obtain ⟨hb₀,hba,_,_,_⟩ := mass_equations ht hl hu
  have hbr := (hc.eventually_const_lt hl).and (hc.eventually_lt_const hu)
  have hpr : ∀ᶠ n in atTop, (t : ℝ)*u n+v n = 1 ∧
      (t : ℝ)*(u n)^2+(v n)^2 = p+(1-p)/n :=
    hbr.mono (fun _ q ↦ (mass_equations ht q.1 q.2).2.2.2)
  have hfloor := eventual_moving t p u v ha' hb' hb₀ hba hpr
  let W := fun n ↦ ((weight t n (u n):ℝ) / n.factorial) / movingB t H p n
  have hw : Tendsto (fun j ↦ W (N j)) atTop (𝓝 r) :=
    floor_phase h ht hl hu hN (hc.comp hN) hf
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hb₀ (hb₀.trans hba)) _
  have hinv := hw.inv₀ hr.ne'
  filter_upwards [hN.eventually hfloor,hN.eventually (movingB_pos H ht hl hu),
    hw.eventually_const_lt hr,hw.eventually_const_lt (sub_lt_self _ hε),
    hinv.eventually_lt_const (lt_add_of_pos_right _ hε)] with j hfl hB hW hl' hu'
  obtain ⟨_,_,_,hp,hm⟩ := hfl
  constructor
  · exact hl'.le.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity)) hB.le)
  · refine le_trans ?_ hu'.le
    rw [minusRatio,← one_div,le_div_iff₀ hW]
    dsimp only [W]
    rw [mul_assoc,mul_div_cancel₀ _ hB.ne',← mul_div_assoc,div_le_one (by positivity)]
    exact_mod_cast hm

theorem phase_zero (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p)
    (hN : Tendsto N atTop atTop)
    (hf : Tendsto (fun j ↦ Int.fract ((N j:ℝ) * largeMass t (cap p (N j)))) atTop (𝓝 0)) :
    Tendsto (plusRatio t H p ∘ N) atTop (𝓝 1) ∧
      Tendsto (minusRatio t H p ∘ N) atTop (𝓝 1) := by
  have hh (ε : ℝ) (he : 0 < ε) : ∀ᶠ j in atTop,
      1-ε ≤ plusRatio t H p (N j) ∧ minusRatio t H p (N j) ≤ 1+ε := by
    simpa only [mul_zero,Real.rpow_zero,inv_one] using phase_bounds h ht hl hu hN hf he
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hh ((1-a)/2) (by linarith)] with j hj
      exact lt_of_lt_of_le (by linarith) hj.1
    · intro b hb
      filter_upwards [hN.eventually (sharp_sides h ht hl hu hs
        (show 0 < (b-1)/2 by linarith))] with j hj
      exact lt_of_le_of_lt hj.1 (by linarith)
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hN.eventually (sharp_sides h ht hl hu hs
        (show 0 < (1-a)/2 by linarith))] with j hj
      exact lt_of_lt_of_le (by linarith) hj.2
    · intro b hb
      filter_upwards [hh ((b-1)/2) (by linarith)] with j hj
      exact lt_of_le_of_lt hj.2 (by linarith)

theorem phase_limits (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p)
    (hN : Tendsto N atTop atTop)
    (hf : Tendsto (fun j ↦ Int.fract ((N j:ℝ) * largeMass t (cap p (N j)))) atTop (𝓝 0)) :
    limsup (plusRatio t H p) atTop = 1 ∧ liminf (minusRatio t H p) atTop = 1 := by
  obtain ⟨hp,hm⟩ := phase_zero h ht hl hu hs hN hf
  obtain ⟨⟨c,C,_,_,he⟩,hp',hm'⟩ := extremal_scales h ht hl hu hs
  have hb₁ : IsBoundedUnder (· ≤ ·) atTop (plusRatio t H p) :=
    ⟨C,eventually_map.mpr (he.mono (fun _ q ↦ q.1.2))⟩
  have hb₂ : IsBoundedUnder (· ≥ ·) atTop (minusRatio t H p) :=
    ⟨c,eventually_map.mpr (he.mono (fun _ q ↦ q.2.1))⟩
  refine ⟨le_antisymm hp' ?_,le_antisymm ?_ hm'⟩
  · by_contra! hlt
    obtain ⟨b,hb,hb'⟩ := exists_between hlt
    have hu := hN.eventually (eventually_lt_of_limsup_lt hb hb₁)
    exact (not_le_of_gt hb') (le_of_tendsto hp (hu.mono fun _ q ↦ q.le))
  · by_contra! hlt
    obtain ⟨b,hb,hb'⟩ := exists_between hlt
    have hl := hN.eventually (eventually_lt_of_lt_liminf hb' hb₂)
    exact (not_le_of_gt hb) (ge_of_tendsto hm (hl.mono fun _ q ↦ q.le))

#print axioms phase_bounds
#print axioms phase_zero
#print axioms phase_limits
end
end KiwiLean.P6b.Extremes
