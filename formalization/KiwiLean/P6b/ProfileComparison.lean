import KiwiLean.P6b.ProfileOffsets

/-! The converse comparison for a small class supplied by an arbitrary
partition. The lattice score only needs comparison at bounded offsets:
over *all* negative offsets the exponential surrogate need not be valid. -/
namespace KiwiLean.P6b.Spread
open Filter
open scoped Topology
noncomputable section

variable {γ J : ℝ} {h : ℕ → ℕ} {k : ℕ}

theorem score_above_floor (hγ : 0 ≤ γ) (hf : h (⌈J⌉₊+1) = 0) (hk : ⌊J⌋₊ ≤ k) :
    offsetScore γ J h k ≤ candidateMaximum γ J h := by
  unfold candidateMaximum
  by_cases he : k = ⌊J⌋₊
  · rw [he]
    exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  by_cases hc : k = ⌈J⌉₊
  · rw [hc]
    exact le_max_left _ _
  have hgap := Nat.ceil_le_floor_add_one J
  exact le_trans (score_le_earlier_free hγ hf (by omega)) (le_max_right _ _)

variable {t : ℕ} {p d : ℝ} {N j : ℕ → ℕ}

theorem profile_bounded_compare (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, -R ≤ (k:ℝ)-target t p n →
      offsetScore (gamma t p) (target t p n) (penalty t p n) k ≤ profileMax t p n := by
  have hγ := (gamma_pos ht hl hu).le
  filter_upwards [eventually_window ht hl hu,
    (slopeScale_atTop ht hl hu).eventually (eventually_ge_atTop (Real.exp (gamma t p*(2+R))))]
    with n w hs
  intro k hk
  by_cases h : ⌊target t p n⌋₊ ≤ k
  · exact score_above_floor hγ w.free h
  have h₁ : k+1 ≤ ⌊target t p n⌋₊ := lt_of_not_ge h
  have h₁' : (k:ℝ)+1 ≤ ⌊target t p n⌋₊ := by exact_mod_cast h₁
  have h₂ : 1 ≤ target t p n-k := by linarith only [h₁', Nat.floor_le w.nonneg]
  have h₃ : k ≤ n := le_trans (le_of_not_ge h)
    ((Nat.floor_le_ceil _).trans ((Nat.le_succ _).trans w.fits))
  have h₄ := (mul_le_mul_of_nonneg_left h₂ ((Real.exp_pos _).le.trans hs)).trans (w.lower _ h₃)
  unfold profileMax candidateMaximum
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  rw [score_le_free w.free]
  refine le_trans (Real.exp_le_exp.mpr ?_) (show Real.exp (gamma t p*(2+R)) ≤
    (penalty t p n k:ℝ)+1 by linarith only [hs,h₄])
  rw [Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (by linarith only [hk,Nat.ceil_lt_add_one w.nonneg]) hγ

/-- At limiting offset zero, this retains the full integer penalty. -/
theorem profile_offset_compare (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-target t p (N i)) atTop (𝓝 d)) :
    ∀ᶠ i in atTop, offsetScore (gamma t p) (target t p (N i))
      (penalty t p (N i)) (j i) ≤ profileMax t p (N i) := by
  filter_upwards [hN.eventually (profile_bounded_compare ht hl hu (1-d)),
    hd.eventually_const_lt (show -(1-d) < d by linarith)] with i hi hi'
  exact hi _ hi'.le

/-- At positive limiting offset, even the *unpenalized* exponential
is dominated, without requiring the given index to be feasible. -/
theorem profile_positive_compare (ht : 1 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-target t p (N i)) atTop (𝓝 d))
    (hd₀ : 0 < d) :
    ∀ᶠ i in atTop, Real.exp (-(gamma t p)*((j i:ℝ)-target t p (N i))) ≤
      profileMax t p (N i) := by
  have hγ := (gamma_pos ht hl hu).le
  have hs : Tendsto (fun i ↦ slopeScale t p (N i)) atTop atTop :=
    (slopeScale_atTop ht hl hu).comp hN
  filter_upwards [hN.eventually (eventually_window ht hl hu), hd.eventually_const_lt
    (half_lt_self hd₀), hs.eventually (eventually_ge_atTop ((9*(t:ℝ)+4)/(d/2))),
    hs.eventually (eventually_ge_atTop 0)] with i w hi h₁ h₂
  have h₀ := ((half_pos hd₀).trans hi).le
  have hji : ⌈target t p (N i)⌉₊ ≤ j i := Nat.ceil_le.mpr (sub_nonneg.mp h₀)
  unfold profileMax candidateMaximum
  refine le_trans ?_ (le_max_right _ _)
  rcases hji.eq_or_lt with he|he
  · have hfit : j i ≤ N i := he.ge.trans ((Nat.le_succ _).trans w.fits)
    have hsmall : (j i:ℝ)-target t p (N i) ≤ 2 := by
      rw [← he]
      linarith only [Nat.ceil_lt_add_one w.nonneg]
    have hf := w.upper (j i) hfit h₀ hsmall
      (((div_le_iff₀ (half_pos hd₀)).mp h₁).trans (mul_le_mul_of_nonneg_left hi.le h₂))
    refine le_trans ?_ (le_max_left _ _)
    rw [he,offsetScore,hf,Nat.cast_zero,zero_add,div_one]
  · refine le_trans ?_ (le_max_right _ _)
    rw [offsetScore,w.free,Nat.cast_zero,zero_add,div_one,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left
      (sub_le_sub (Nat.cast_le.mpr (show ⌈target t p (N i)⌉₊+1 ≤ j i from he)) le_rfl)
      (neg_nonpos.mpr hγ)

#print axioms profile_bounded_compare
#print axioms profile_offset_compare
#print axioms profile_positive_compare
end
end KiwiLean.P6b.Spread
