import KiwiLean.S0012.CappedWayLaw
import KiwiLean.S0012.CappedWords
import KiwiLean.S0012.WayCensorLoss

/-! The loss bound is summed over a fixed finite set of addresses *before*
choosing a route. It is relative to the expected number of actual capped
markers, not to the total number of possible stems. -/
namespace KiwiLean.S0012.Schedule
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable (s : Schedule) (ν : Measure ℕ) [IsProbabilityMeasure ν]

def capEligible (n : ℕ) := {T : Tree | s.eligible (fun U => s.CensoredOK U n) n T}

def nearTail (n : ℕ) : ℝ≥0∞ :=
  ∑ j∈Finset.Ioo n (s.far n),gw ν {U : Tree | nearMarker (s.marker j) (s.depth j) U}

theorem actual_censor_loss (n L : ℕ) (hL : L≤s.depth n)
    (hc : ∀ j, n<j → j<s.far n → s.cap n < s.marker j ∧ s.cap j < s.marker n ∧ s.marker n ≠ s.marker j) :
    gw ν (wayAt (s.cap n) (s.marker n) L) ≤ gw ν (s.capEligible n)+
      (L:ℝ≥0∞)*(s.cap n:ℝ≥0∞)*(cappedMean ν (s.cap n)^L*ν {s.marker n})*s.nearTail ν n := by
  let B:=s.cap n; let D:=s.marker n; let W:=capWords B L
  let H (w : Address) := {T : Tree | way B D T w ∧ ¬ s.route (fun Y => s.CensoredOK Y n) n T w}
  have hh : wayAt B D L ⊆ s.capEligible n ∪ ⋃ w∈W,H w := by
    rintro T ⟨w,hw,h⟩
    by_cases hr : s.route (fun Y=>s.CensoredOK Y n) n T w
    · exact Or.inl ⟨w,hw.trans_le hL,hr⟩
    · have hW : w∈W := by change w∈capWords B L;rw [←hw];exact way_mem_capWords h
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,hW,h,hr⟩)
  apply (measure_mono hh).trans (le_trans (measure_union_le _ _) (add_le_add_right _ _))
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ w∈W,((L:ℝ≥0∞)*(B:ℝ≥0∞)*gw ν {T : Tree | way B D T w})*s.nearTail ν n := by
      apply Finset.sum_le_sum; intro w hw
      apply (s.fixed_stem_censor_loss ν n w hc).trans
      have hlen := mem_capWords_length hw
      have hc' : (sideRoots B w).card ≤ L*B := hlen ▸ sideRoots_card B w
      exact mul_le_mul_left (mul_le_mul_left (by exact_mod_cast hc') _) _
    _ = _ := by
      rw [←Finset.sum_mul,←Finset.mul_sum,sum_way_probability]

theorem nearTail_finite (n : ℕ) : s.nearTail ν n ≠ ∞ := by
  unfold nearTail;exact ENNReal.sum_ne_top.mpr (fun j _=>measure_ne_top _ _)

theorem cappedMean_finite (B : ℕ) : cappedMean ν B≠∞ := by
  unfold cappedMean
  rw [tsum_eq_sum (s:=Finset.range (B+1))]
  · exact ENNReal.sum_ne_top.mpr (fun k _ => ENNReal.mul_ne_top (measure_ne_top ν _) (by split <;> finiteness))
  · intro k hk; have h : ¬k≤B := fun H => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le H)); simp [h]

theorem actual_censored_probability (n L : ℕ) (hL : L≤s.depth n)
    (hc : ∀ j, n<j → j<s.far n → s.cap n < s.marker j ∧ s.cap j < s.marker n ∧ s.marker n ≠ s.marker j) :
    let a := cappedMeanReal ν (s.cap n)
    let p := ν.real {s.marker n}
    let loss := (s.cap n:ℝ)*p*(∑ i∈Finset.range L,a^i) + (L:ℝ)*(s.cap n:ℝ)*(s.nearTail ν n).toReal
    p*a^L*(1-loss)≤(gw ν).real (s.capEligible n) := by
  have H := s.actual_censor_loss ν n L hL hc
  have hf : (L:ℝ≥0∞)*(s.cap n:ℝ≥0∞)*(cappedMean ν (s.cap n)^L*ν {s.marker n})*s.nearTail ν n ≠ ∞ := by
    have := s.nearTail_finite ν n; have := cappedMean_finite ν (s.cap n); finiteness
  have HR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hf⟩) H
  simp only [ENNReal.toReal_add (measure_ne_top _ _) hf,ENNReal.toReal_mul,ENNReal.toReal_pow,
    cappedMeanReal_eq,ENNReal.toReal_natCast] at HR
  have HL := (actual_capped_survival ν (s.cap n) (s.marker n) L).1
  dsimp only
  simp only [Measure.real] at HL ⊢
  nlinarith [HL,HR]

#print axioms actual_censored_probability
end
end KiwiLean.S0012.Schedule
