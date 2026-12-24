import KiwiLean.R191.HullExpectedGain
import KiwiLean.R191.GainAsymptotics

/-! # Uniform lower separation of the two expected hull-volume gains

All constants are independent of the container. A single fixed forbidden
cap and a single half-scale patch are chosen for each wet point before
sampling. No law conditioned on a random set of active patches is needed.
-/
set_option autoImplicit false

open MeasureTheory Set Module Filter
open scoped ENNReal Topology

noncomputable section
namespace KiwiLean.R191

def wetGainWeight (d : ℕ) : ℝ := (1/8:ℝ)^d * coreFraction d * (1/2:ℝ)^d
def wetHitWeight (d : ℕ) : ℝ := coreFraction d * (1/2:ℝ)^d / 2
def wetCost (d : ℕ) : ℝ := 2^d + (1/2:ℝ)^d

theorem wetGainWeight_pos (d : ℕ) : 0 < wetGainWeight d := by
  have := coreFraction_pos d
  unfold wetGainWeight
  positivity

theorem wetHitWeight_pos (d : ℕ) : 0 < wetHitWeight d := by
  have := coreFraction_pos d
  unfold wetHitWeight
  positivity

theorem wetCost_pos (d : ℕ) : 0 < wetCost d := by
  unfold wetCost
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} {x : E} {n d : ℕ}

theorem wet_meanGain_bound (hd : finrank ℝ E = d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : μ K = 1) (hn : 0 < (n:ℝ)) (hsmall : 1/(n:ℝ) < (1/8:ℝ)^d)
    (hbig : wetCost d ≤ (n:ℝ)) (hx : x ∈ wetPart μ K (1/n)) :
    (wetGainWeight d * (n.choose (d+1):ℝ) * (wetHitWeight d/n)^(d+1) *
        (1 - wetCost d/n)^(n-(d+1))) / n ≤
      meanGain (μ.restrict K) (clippedHullVolume μ K) n x := by
  subst d
  let d := finrank ℝ E
  let m := d+1
  obtain ⟨A,D,hAK,hA,hAv,hDK,hD,hDc,hDv,hDA,hgain⟩ :=
    wet_gain_patch μ hK hc hvol (by positivity) hsmall hx
  let T := K \ (A ∪ D)
  have hT : MeasurableSet T := hK.measurableSet.diff (hA.union hD).measurableSet
  have hTD : Disjoint T D := Set.disjoint_left.mpr fun _ h h' => h.2 (.inr h')
  have hTA : Disjoint T A := Set.disjoint_left.mpr fun _ h h' => h.2 (.inl h')
  have hTv : 1 - wetCost d/n ≤ μ.real T := by
    unfold T
    rw [measureReal_sdiff (union_subset hAK hDK) (hA.union hD).measurableSet hK.measure_ne_top,
      show μ.real K = 1 by simp [Measure.real,hvol]]
    apply sub_le_sub_left
    refine (measureReal_union_le A D).trans ((add_le_add hAv hDv.le).trans_eq ?_)
    unfold wetCost d
    ring
  have hT0 : 0 ≤ 1 - wetCost d/n := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa using hbig))
  let p := (n.choose m : ℝ) * (wetHitWeight d/n)^m * (1 - wetCost d/n)^(n-m)
  have hp : 0 ≤ p := by
    have := wetHitWeight_pos d
    unfold p
    positivity
  have hhit (y) (hy : y ∈ symCore μ D) :
      p ≤ (iid (μ.restrict K) n).real (hullHit y (Fin n) ∩ univ.pi fun _ => Aᶜ) := by
    have hm : wetHitWeight d/n ≤ μ.real (macbeath D y)/2 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hy.2 (by norm_num : (0:ℝ) ≤ 2))
      rw [hDv]
      unfold wetHitWeight d
      exact le_of_eq (by ring)
    refine le_trans ?_ (hullHit_with_avoidance μ hvol y hD hDK hT sdiff_subset
      hTD hTA hDA n m (Nat.lt_succ_self _))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (wetHitWeight_pos _).le hn.le)
        hm _) (Nat.cast_nonneg _)) (pow_le_pow_left₀ hT0 hTv _) (pow_nonneg hT0 _)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
          (div_nonneg measureReal_nonneg (by norm_num)) _))
  have hg := patch_meanGain_ge μ hK hc hvol (wetPart_subset μ K _ hx) hA.measurableSet
    (measurableSet_symCore μ hD.isClosed) (fun _ h => h.1) hDK
    (by positivity : 0 ≤ (1/8:ℝ)^finrank ℝ E) hgain hhit
  refine le_trans ?_ hg
  have hb := measureReal_symCore_ge μ hD hDc
  rw [hDv] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (1/8:ℝ)^finrank ℝ E)) hp)
  unfold p m wetGainWeight d
  exact le_of_eq (by ring)

/-- One d-dependent gain gap and a common sample cutoff work for every
unit-volume compact convex set in the given dimension. -/
theorem eventual_volume_gains (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ K : Set E,
      finrank ℝ E = d → IsCompact K → Convex ℝ K → μ K = 1 →
      (∀ x ∈ wetPart μ K (1/n), a/(n:ℝ) ≤
        meanGain (μ.restrict K) (clippedHullVolume μ K) n x) ∧
      ∃ B : Set E, B ⊆ K ∧ MeasurableSet B ∧ coreFraction d ≤ μ.real B ∧
        ∀ x ∈ B, meanGain (μ.restrict K) (clippedHullVolume μ K) n x ≤ (a/2)/(n:ℝ) := by
  obtain ⟨a,ha,hw⟩ := wet_asymptotic (d+1) (wetGainWeight_pos d) (wetHitWeight_pos d)
    (wetCost_pos d)
  let δ := (coreFraction d / 2) ^ (d+1)
  have hδ : 0 < δ := pow_pos (half_pos (coreFraction_pos d)) _
  have hδ' : δ ≤ 1 := by
    apply pow_le_one₀ (half_pos (coreFraction_pos d)).le
    unfold coreFraction
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := d)]
  have hdeep := deep_asymptotic (Nat.succ_pos d) hδ hδ' ha
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,hdeep,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (wetCost d)),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show (0:ℝ) < (1/8:ℝ)^d by positivity))] with n hw' hd' hbig hsmall
  intro K hd hK hc hvol
  have hn := (wetCost_pos d).trans_le hbig
  refine ⟨fun x hx => (div_le_div_of_nonneg_right hw' hn.le).trans
    (wet_meanGain_bound μ hd hK hc hvol hn hsmall hbig hx),symCore μ K,
    fun _ h => h.1,measurableSet_symCore μ hK.isClosed,?_,?_⟩
  · simpa [Measure.real,hvol,hd] using measureReal_symCore_ge μ hK hc
  · intro x hx
    refine (deep_meanGain_bound μ hK hvol hx n).trans ?_
    rw [hd]
    exact hd'

end KiwiLean.R191
end

