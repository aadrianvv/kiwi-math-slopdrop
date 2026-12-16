import KiwiLean.R404.TriangularLargeArmCrossing

/-! R404 PROOF §4 (8), subcritical large radii. The only external
inputs are ordinary one-arm estimates at lengths up to the
correlation scale T and a subcritical rectangle-crossing exponential
bound. Integer floors, the finite radius event, and the factorization
into disjoint inner and exterior tests are verified. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

/-- Raw percolation inputs in the ordinary rectangle form, without
a cluster-radius tail estimate as a premise. The exponential
estimate is stated with a prefactor, so its extension to small
rectangles below T uses only the trivial upper bound. -/
structure SubcriticalTailInputs (p : Set.Icc (0 : ℝ) 1) (T A B c : ℝ) : Prop where
  inner_arm : ∀ L : ℕ, 0 < L → (L : ℝ) ≤ T →
    (siteLaw p).real (fullPlaneArm 0 L) ≤ A * (L : ℝ)^(-armExponent)
  rectangle : ∀ s : ℕ, 0 < s →
    (siteLaw p).real (openHorizontalCrossing s) ≤ B * Real.exp (-(c*((s : ℝ)/T)))

def subcriticalLargeTailConstant (A B c : ℝ) : ℝ :=
  max (4*A*(32 : ℝ)^armExponent*B) ((8 : ℝ)^armExponent * Real.exp c)

theorem subcritical_large_finiteRadius_tail {T A B c u : ℝ}
    (hT : 1 ≤ T) (hU : T ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (p : Set.Icc (0 : ℝ) 1) (H : SubcriticalTailInputs p T A B c) :
    (siteLaw p).real (terminalShell clusterRadius u) ≤
      subcriticalLargeTailConstant A B c * T^(-armExponent) * Real.exp (-(c/8*(u/T))) := by
  let C := subcriticalLargeTailConstant A B c
  have hT' : 0 < T := by linarith
  have hu : 0 < u := hT'.trans_le hU
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  by_cases hu8 : 8 ≤ u
  · let s := ⌊u/4⌋₊
    let L := max 1 ⌊T/16⌋₊
    have hsFloor : (s : ℝ) ≤ u/4 := Nat.floor_le (by positivity)
    have hsFloor' : u/4 < (s : ℝ)+1 := Nat.lt_floor_add_one _
    have hsU : u/8 ≤ (s : ℝ) := by linarith
    have hs₂ : 2 ≤ s := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
    have hs : 0 < s := by omega
    have hL : 0 < L := (Nat.zero_lt_one).trans_le (le_max_left _ _)
    have hL₁ : (L : ℝ) = max 1 (⌊T/16⌋₊ : ℝ) := by unfold L; norm_cast
    have hLFloor : (⌊T/16⌋₊ : ℝ) ≤ T/16 := Nat.floor_le (by positivity)
    have hLFloor' : T/16 < (⌊T/16⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
    have hLT : (L : ℝ) ≤ T := by
      rw [hL₁]
      exact max_le hT (hLFloor.trans (by linarith))
    have hLL : T/32 ≤ (L : ℝ) := by
      rw [hL₁]
      by_cases h : T ≤ 32
      · exact (show T/32 ≤ (1 : ℝ) by linarith).trans (le_max_left _ _)
      · exact (show T/32 ≤ (⌊T/16⌋₊ : ℝ) by linarith).trans (le_max_right _ _)
    have hLs : L < s := by
      have hR : (L : ℝ) < (s : ℝ) := by
        rw [hL₁,max_lt_iff]
        exact ⟨by exact_mod_cast (show 1 < s by omega),hLFloor.trans_lt (by linarith)⟩
      exact_mod_cast hR
    have h4 : (((4*s : ℕ) : ℝ)) ≤ u := by push_cast; linarith
    have hArm : (siteLaw p).real (fullPlaneArm 0 L) ≤ A * ((32 : ℝ)^armExponent * T^(-armExponent)) := by
      refine (H.inner_arm L hL hLT).trans (mul_le_mul_of_nonneg_left ?_ hA)
      have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < T/32) hLL (neg_nonpos.mpr ha)
      rw [Real.div_rpow hT'.le (by norm_num : (0 : ℝ) ≤ 32),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 32),
        div_inv_eq_mul,mul_comm] at hh
      exact hh
    have hCross : (siteLaw p).real (openHorizontalCrossing s) ≤ B * Real.exp (-(c/8*(u/T))) := by
      refine (H.rectangle s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
      apply neg_le_neg
      have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsU hT'.le) hc.le
      rwa [show c*(u/8/T) = c/8*(u/T) by ring] at hh
    refine (measureReal_terminalShell_le_four_arm_mul_crossing h4 hL hLs p).trans ?_
    calc
      _ ≤ (4*(A*((32 : ℝ)^armExponent*T^(-armExponent)))) *
            (B * Real.exp (-(c/8*(u/T)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hArm (by norm_num)) hCross measureReal_nonneg (by positivity)
      _ = (4*A*(32 : ℝ)^armExponent*B)*T^(-armExponent)*Real.exp (-(c/8*(u/T))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity)
  · have hT8 : T ≤ 8 := hU.trans (le_of_not_ge hu8)
    have hTpow : 1 ≤ (8 : ℝ)^armExponent * T^(-armExponent) := by
      rw [Real.rpow_neg hT'.le,← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hT' _)).mpr (by
        rw [one_mul]; exact Real.rpow_le_rpow hT'.le hT8 ha)
    have huT : u/T ≤ 8 := (div_le_iff₀ hT').mpr (by linarith)
    have hExp : 1 ≤ Real.exp c * Real.exp (-(c/8*(u/T))) := by
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      nlinarith
    have hMass : (siteLaw p).real (terminalShell clusterRadius u) ≤ 1 := by
      simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
        (measureReal_mono (μ := siteLaw p) (Set.subset_univ (terminalShell clusterRadius u)))
    refine hMass.trans ?_
    calc
      _ ≤ ((8 : ℝ)^armExponent*T^(-armExponent)) * (Real.exp c*Real.exp (-(c/8*(u/T)))) :=
        one_le_mul_of_one_le_of_one_le hTpow hExp
      _ = ((8 : ℝ)^armExponent*Real.exp c)*T^(-armExponent)*Real.exp (-(c/8*(u/T))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity)

#print axioms subcritical_large_finiteRadius_tail

end KiwiLean.R404.Triangular
