import KiwiLean.P6b.ProfileOffsets

/-! Away from the O(1/n) integer window the raw ceiling is free and
wins the comparison. The distance here is written explicitly using the
adjacent integers, so the criterion also covers moving targets. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6b.Deletion KiwiLean.P6b.Extremes Filter
open scoped Topology
noncomputable section

def latticeDistance (J : ℝ) : ℝ :=
  min (J-⌊J⌋₊) ((⌈J⌉₊:ℝ)-J)

variable {t n : ℕ} {p : ℝ} {N : ℕ → ℕ}

theorem OffsetWindow.typical (w : OffsetWindow t p n) (hγ : 0 ≤ gamma t p)
    (h : 9*(t:ℝ)+4+Real.exp (gamma t p) ≤
      slopeScale t p n * latticeDistance (target t p n)) :
    profileMax t p n =
      Real.exp (-(gamma t p)*((⌈target t p n⌉₊:ℝ)-target t p n)) := by
  let J := target t p n
  have hS : 0 ≤ slopeScale t p n := le_trans (by positivity) w.large
  have hfit : ⌈J⌉₊ ≤ n := (Nat.le_succ _).trans w.fits
  have h₁ : latticeDistance J ≤ (⌈J⌉₊:ℝ)-J := min_le_right _ _
  have h₂ : latticeDistance J ≤ J-⌊J⌋₊ := min_le_left _ _
  have hf : penalty t p n ⌈J⌉₊ = 0 := by
    refine w.upper _ hfit (sub_nonneg.mpr (Nat.le_ceil J)) ?_ ?_
    · have hJ : 0 ≤ J := w.nonneg
      linarith only [Nat.ceil_lt_add_one hJ]
    · have hh := h.trans (mul_le_mul_of_nonneg_left h₁ hS)
      exact le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) hh
  have hbig := ((h.trans (mul_le_mul_of_nonneg_left h₂ hS)).trans
    (w.lower _ ((Nat.floor_le_ceil J).trans hfit)))
  have he : Real.exp (gamma t p) ≤ (penalty t p n ⌊J⌋₊:ℝ)+1 := by
    linarith only [hbig,Nat.cast_nonneg (α := ℝ) t]
  have hwin : offsetScore (gamma t p) J (penalty t p n) ⌊J⌋₊ ≤
      offsetScore (gamma t p) J (penalty t p n) ⌈J⌉₊ := by
    rw [score_le_free hf]
    have hg : (⌈J⌉₊:ℝ) ≤ (⌊J⌋₊:ℝ)+1 := by exact_mod_cast Nat.ceil_le_floor_add_one J
    exact (Real.exp_le_exp.mpr (mul_le_of_le_one_right hγ (by linarith only [hg]))).trans he
  rw [profileMax,candidateMaximum,
    max_eq_left (score_le_earlier_free (J := J) hγ hf (Nat.le_succ _)),max_eq_right hwin]
  rw [offsetScore,hf,Nat.cast_zero,zero_add,div_one]

theorem profile_typical (ht : 1 ≤ t) (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ))
    (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (N i:ℝ)*latticeDistance (target t p (N i))) atTop atTop) :
    ∀ᶠ i in atTop, profileMax t p (N i) =
      Real.exp (-(gamma t p)*((⌈target t p (N i)⌉₊:ℝ)-target t p (N i))) := by
  let g := largeMass t p - smallMass t p
  let M := 9*(t:ℝ)+4+Real.exp (gamma t p)
  have hg : 0 < g := sub_pos.mpr (mass_equations ht hl hu).2.1
  have hA : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
  have hB : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have hg' : Tendsto (fun i ↦ largeMass t (cap p (N i))-smallMass t (cap p (N i)))
      atTop (𝓝 g) := ((hA.sub hB).tendsto p).comp ((cap_tendsto p).comp hN)
  filter_upwards [hN.eventually (eventually_window ht hl hu),
    hg'.eventually_const_lt (half_lt_self hg), hd.eventually (eventually_ge_atTop (M/(g/2))),
    hd.eventually (eventually_ge_atTop 0)] with i w hi h₁ h₂
  apply w.typical (gamma_pos ht hl hu).le
  have hh := ((div_le_iff₀ (half_pos hg)).mp h₁).trans (mul_le_mul_of_nonneg_left hi.le h₂)
  unfold slopeScale
  rw [mul_right_comm (N i:ℝ)]
  exact hh

#print axioms OffsetWindow.typical
#print axioms profile_typical
end
end KiwiLean.P6b.Spread
