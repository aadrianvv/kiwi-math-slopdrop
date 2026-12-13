import KiwiLean.P6b.OffsetScore
import KiwiLean.P6b.OffsetCost
import KiwiLean.P6b.SpreadPositive
import KiwiLean.P6b.MovingEnvelope

/-! The three raw lattice candidates collapse to two adjacent candidates.
The cutoff is the *integer* cost of the earlier one, not the unrounded
collision gap. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6b.Deletion KiwiLean.P6b.Extremes Filter
open scoped Topology
noncomputable section

def target (t : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*smallMass t (cap p n)

def slopeScale (t : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*(largeMass t (cap p n)-smallMass t (cap p n))

def penalty (t : ℕ) (p : ℝ) (n j : ℕ) : ℕ :=
  cost t n j (cap p n)

def profileMax (t : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  candidateMaximum (gamma t p) (target t p n) (penalty t p n)

def chosen (t : ℕ) (p : ℝ) (n : ℕ) : ℕ :=
  bestIndex (gamma t p) (target t p n) (penalty t p n)

structure OffsetWindow (t : ℕ) (p : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ target t p n
  fits : ⌈target t p n⌉₊+1 ≤ n
  large : 2*(9*(t:ℝ)+4) ≤ slopeScale t p n
  profit : 2*Real.exp (2*gamma t p) ≤ slopeScale t p n
  lower : ∀ j ≤ n, slopeScale t p n * (target t p n-j) ≤ (penalty t p n j:ℝ)
  upper : ∀ j ≤ n, 0 ≤ (j:ℝ)-target t p n → (j:ℝ)-target t p n ≤ 2 →
    9*(t:ℝ)+4 ≤ slopeScale t p n * ((j:ℝ)-target t p n) → penalty t p n j = 0

variable {t n : ℕ} {p : ℝ}

theorem gamma_pos (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) :
    0 < gamma t p := by
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  have he := Real.log_lt_sub_one_of_pos (div_pos hb ha)
    (by intro h; exact hba.ne (((div_eq_iff ha.ne').mp h).trans (one_mul _)))
  rw [Real.log_div hb.ne' ha.ne'] at he
  rw [gamma, Real.log_div ha.ne' hb.ne', sub_div, div_self ha.ne']
  linarith only [he]

private theorem cast_times_pos {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*f n) atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (M/(a/2))),
    hf.eventually_const_lt (half_lt_self ha)] with n h₁ h₂
  exact ((div_le_iff₀ (half_pos ha)).mp h₁).trans
    (mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg _))

theorem slopeScale_atTop (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) :
    Tendsto (slopeScale t p) atTop atTop := by
  have hA : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
  have hB : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  exact cast_times_pos (((hA.sub hB).tendsto p).comp (cap_tendsto p))
    (sub_pos.mpr (mass_equations ht hl hu).2.1)

theorem eventually_window (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) :
    ∀ᶠ n in atTop, OffsetWindow t p n := by
  obtain ⟨hb,hba,_,hm,_⟩ := mass_equations ht hl hu
  have hb' : 0 < 1-smallMass t p := by
    have h := mul_pos (Nat.cast_pos.mpr ht : 0 < (t:ℝ)) (hb.trans hba)
    linarith only [h,hm]
  have hB : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hf := cast_times_pos (((hB.tendsto p).comp (cap_tendsto p)).const_sub 1) hb'
  have hs := slopeScale_atTop ht hl hu
  filter_upwards [(cap_tendsto p).eventually_const_lt hl, (cap_tendsto p).eventually_lt_const hu,
    hf.eventually (eventually_ge_atTop 2), hs.eventually (eventually_ge_atTop (2*(9*(t:ℝ)+4))),
    hs.eventually (eventually_ge_atTop (2*Real.exp (2*gamma t p)))] with n hn hu' hfit h₁ h₂
  obtain ⟨hbₙ,_,_,hmₙ,hxₙ⟩ := mass_equations ht hn hu'
  have hJ : 0 ≤ target t p n := mul_nonneg (Nat.cast_nonneg _) hbₙ.le
  refine ⟨hJ,?_,h₁,h₂,fun _ hj ↦ cost_lower ht hj hmₙ hxₙ,
    fun _ hj ↦ cost_zero ht hj hmₙ hxₙ⟩
  have hfit' : 2 ≤ (n:ℝ)-target t p n := by
    simpa only [Function.comp_apply, mul_sub, mul_one, target] using hfit
  have h : (⌈target t p n⌉₊:ℝ)+1 ≤ n := by linarith only [Nat.ceil_lt_add_one hJ, hfit']
  exact_mod_cast h

theorem OffsetWindow.free (w : OffsetWindow t p n) :
    penalty t p n (⌈target t p n⌉₊+1) = 0 := by
  have h₁ : 1 ≤ ((⌈target t p n⌉₊+1:ℕ):ℝ)-target t p n := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.le_ceil (target t p n)]
  have h₂ : ((⌈target t p n⌉₊+1:ℕ):ℝ)-target t p n ≤ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one w.nonneg]
  refine w.upper _ w.fits (by linarith only [h₁]) h₂ ?_
  have hS : 0 ≤ slopeScale t p n := le_trans (by positivity) w.large
  have hh := mul_le_mul_of_nonneg_left h₁ hS
  linarith only [hh,w.large,hS]

theorem OffsetWindow.expensive (w : OffsetWindow t p n)
    (hc : penalty t p n ⌈target t p n⌉₊ ≠ 0) (hne : ⌊target t p n⌋₊ ≠ ⌈target t p n⌉₊) :
    Real.exp (2*gamma t p) ≤ (penalty t p n ⌊target t p n⌋₊:ℝ)+1 := by
  let J := target t p n
  have hfit : ⌈J⌉₊ ≤ n := le_trans (Nat.le_succ _) w.fits
  have hlow : ⌊J⌋₊+1 ≤ ⌈J⌉₊ := lt_of_le_of_ne (Nat.floor_le_ceil J) hne
  have hlow' : (⌊J⌋₊:ℝ)+1 ≤ ⌈J⌉₊ := by exact_mod_cast hlow
  have hS : 0 ≤ slopeScale t p n := le_trans (by positivity) w.large
  have hclose : (⌈J⌉₊:ℝ)-J < 1/2 := by
    by_contra! h
    apply hc
    refine w.upper _ hfit (sub_nonneg.mpr (Nat.le_ceil J)) ?_ ?_
    · have hJ : 0 ≤ J := w.nonneg
      linarith only [Nat.ceil_lt_add_one hJ]
    · have hh := mul_le_mul_of_nonneg_left h hS
      linarith only [hh,w.large]
  have hfar : 1/2 ≤ J-⌊J⌋₊ := by linarith only [hclose,hlow']
  have hi := (mul_le_mul_of_nonneg_left hfar hS).trans
    (w.lower _ ((Nat.floor_le_ceil J).trans hfit))
  linarith only [hi,w.profit]

theorem OffsetWindow.compare (w : OffsetWindow t p n) (hγ : 0 ≤ gamma t p) :
    profileMax t p n =
      max (offsetScore (gamma t p) (target t p n) (penalty t p n)
        (leftIndex (target t p n) (penalty t p n)))
      (offsetScore (gamma t p) (target t p n) (penalty t p n)
        (rightIndex (target t p n) (penalty t p n))) :=
  candidate_pair hγ w.free w.expensive

theorem OffsetWindow.score (w : OffsetWindow t p n) (hγ : 0 ≤ gamma t p) :
    offsetScore (gamma t p) (target t p n) (penalty t p n) (chosen t p n) =
      profileMax t p n :=
  bestIndex_score hγ w.free w.expensive

theorem profileMax_lower (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) :
    ∀ᶠ n in atTop, Real.exp (-2*gamma t p) ≤ profileMax t p n := by
  filter_upwards [eventually_window ht hl hu] with n w
  exact candidate_lower (gamma_pos ht hl hu).le w.nonneg w.free

#print axioms gamma_pos
#print axioms eventually_window
#print axioms OffsetWindow.compare
#print axioms OffsetWindow.score
#print axioms profileMax_lower
end
end KiwiLean.P6b.Spread
