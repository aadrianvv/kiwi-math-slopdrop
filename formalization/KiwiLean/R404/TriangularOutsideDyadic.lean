import KiwiLean.R404.TriangularReferenceTails
import KiwiLean.R404.TriangularClippedTail
import KiwiLean.R404.TriangularDyadicBounds

/-! R404 §6: recover terminal-shell suppression at the last dyadic
scale, then sum the actual shell differences outside the window. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

def shellVolumePower (j : ℕ) : ℝ := armExponent+volumeExponent*(1+(j:ℝ))

/-- The two Fourier estimates used at the canonical parameters ±1.
The finite shells have the full power envelope for every D; the
terminal shell only has the unweighted estimate. -/
def ReferenceFourierInputs : Prop :=
  ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ (j : ℕ) (D : ℝ), 0 ≤ D →
    ∃ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (2:ℝ)^N ≤ T → T < (2:ℝ)^(N+1) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ k < N,
        |diff j (shellMass (nearCriticalProbability s T) ((2:ℝ)^k)) n| ≤
          C * ((2:ℝ)^k)^(-shellVolumePower j) *
            min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass (nearCriticalProbability s T) ((2:ℝ)^N)) n| ≤
        U * ((2:ℝ)^N)^(-shellVolumePower j)

theorem referenceFourierInputs_uniform_levels (h : ReferenceFourierInputs)
    (j : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ T₀ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧
    ∀ p : Set.Icc (0:ℝ) 1, T₀ ≤ referenceRadius p →
    ∀ N : ℕ, (2:ℝ)^N ≤ referenceRadius p → referenceRadius p < (2:ℝ)^(N+1) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ k < N,
        |diff j (shellMass p ((2:ℝ)^k)) n| ≤ C * ((2:ℝ)^k)^(-shellVolumePower j) *
            min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass p ((2:ℝ)^N)) n| ≤ U * ((2:ℝ)^N)^(-shellVolumePower j) := by
  obtain ⟨C₀,U₀,hC₀,hU₀,hplus⟩ := h 1 (.inl rfl) j D hD
  obtain ⟨C₁,U₁,hC₁,hU₁,hminus⟩ := h (-1) (.inr rfl) j D hD
  obtain ⟨T₀,t₀⟩ := eventually_atTop.mp hplus
  obtain ⟨T₁,t₁⟩ := eventually_atTop.mp hminus
  refine ⟨max T₀ T₁,max C₀ C₁,max U₀ U₁,hC₀.trans (le_max_left _ _),hU₀.trans (le_max_left _ _),?_⟩
  intro p hp N hN hNext n hn
  let T := referenceRadius p
  have H (s A B : ℝ)
      (hs : referenceParameter p = s) (hA : A ≤ max C₀ C₁) (hB : B ≤ max U₀ U₁)
      (small : ∀ k < N,
        |diff j (shellMass (nearCriticalProbability s T) ((2:ℝ)^k)) n| ≤
          A*((2:ℝ)^k)^(-shellVolumePower j)*min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D))
      (last : |diff j (lastShellMass (nearCriticalProbability s T) ((2:ℝ)^N)) n| ≤
        B*((2:ℝ)^N)^(-shellVolumePower j)) :
      (∀ k < N, |diff j (shellMass p ((2:ℝ)^k)) n| ≤ max C₀ C₁ * ((2:ℝ)^k)^(-shellVolumePower j) *
        min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass p ((2:ℝ)^N)) n| ≤ max U₀ U₁ * ((2:ℝ)^N)^(-shellVolumePower j) := by
    have Hs : nearCriticalProbability s T = p := hs ▸ probability_reference_eq p
    rw [Hs] at small last
    refine ⟨fun k hk => (small k hk).trans ?_, last.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (by positivity)) (le_min zero_le_one (by positivity))
    · exact mul_le_mul_of_nonneg_right hB (by positivity)
  rcases referenceParameter_cases p with hs | hs
  · obtain ⟨a,b⟩ := t₀ T ((le_max_left _ _).trans hp) N hN hNext n hn
    exact H 1 C₀ U₀ hs (le_max_left _ _) (le_max_left _ _) a b
  · obtain ⟨a,b⟩ := t₁ T ((le_max_right _ _).trans hp) N hN hNext n hn
    exact H (-1) C₁ U₁ hs (le_max_right _ _) (le_max_right _ _) a b

private theorem shellVolumePower_neg {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r^(-shellVolumePower j) = r^(-armExponent)/(r^volumeExponent)^(j+1) := by
  rw [← Real.rpow_natCast (r^volumeExponent),← Real.rpow_mul hr.le,← Real.rpow_sub hr]
  congr 1
  unfold shellVolumePower
  push_cast
  ring

/-- For sufficiently large characteristic length, the exact Eq. (13)
power decay on all outside-window sizes. The terminal minimum is
proved by the checked clipped moment/radius argument. -/
theorem nearReference_outside_cardinalityDecay
    (fourier : ReferenceFourierInputs) {K C c : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c)
    (ordinary : ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 → FiniteRadiusAt p (referenceRadius p) K C c)
    (j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ T₀ ≥ 1, ∃ A ≥ 0, ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 →
      T₀ ≤ referenceRadius p → ∀ n : ℕ, 2 ≤ n → 1 ≤ |cardinalityParameter n p| →
      |scaledCardinalityDiff j n p| ≤ A * (1+|cardinalityParameter n p|)^(-H) := by
  let η := sizeExponent+(1+(j:ℝ))
  let D := η+parameterExponent*H+1
  have hD : 0 ≤ D := by
    dsimp [D,η]
    rw [sizeExponent_eq,parameterExponent_eq]
    positivity
  have gap : 0 < volumeExponent*D-shellVolumePower j := by
    dsimp [D,η,shellVolumePower]
    norm_num [sizeExponent_eq,parameterExponent_eq,volumeExponent,armExponent]
    linarith
  have hexp : armExponent/volumeExponent+(1+(j:ℝ))+parameterExponent*H ≤ D := by
    dsimp [D,η,sizeExponent]; linarith
  obtain ⟨T₁,C₁,U₁,hC₁,hU₁,lower⟩ := referenceFourierInputs_uniform_levels fourier j hD
  obtain ⟨T₂,_C₂,W,_,hW,higher⟩ := referenceFourierInputs_uniform_levels fourier (j+1) hD
  let T₀ := max 1 (max T₁ T₂)
  let k := ⌈D*((j+2:ℕ):ℝ)⌉₊+1
  have hk : D*((j+2:ℕ):ℝ) ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ (⌈D*((j+2:ℕ):ℝ)⌉₊)))
  have hk0 : 0 < k := Nat.succ_pos _
  let C' := max C (K*Real.exp c)
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  let S := C' * ((2*(2*k)).factorial:ℝ)/(c/2)^(2*(2*k)) +
      (volumeArmConstant K*(2:ℝ)^armExponent)^(2*k+1)*((2*k:ℕ):ℝ)^(2*k+1)*72^(2*k)
  let Ctop := max 0 (shellConstant j U₁ W S)
  have htop : 0 ≤ Ctop := le_max_left _ _
  let A := (2:ℝ)^H*(C₁*(1-(1/2:ℝ)^(volumeExponent*D-shellVolumePower j))⁻¹+Ctop)
  have hA : 0 ≤ A := by
    have h := Real.rpow_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) gap
    exact mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg hC₁ (inv_nonneg.mpr (sub_nonneg.mpr h.le))) htop)
  refine ⟨T₀,le_max_left _ _,A,hA,?_⟩
  intro p hp hlarge n hn hout
  let T := referenceRadius p
  have hT : 1 ≤ T := referenceRadius_ge_one p hp
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near hT (by norm_num : (1:ℝ)<2)
  let r : ℝ := (2:ℝ)^N
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have Th : 0 < T := zero_lt_one.trans_le hT
  have hV : r^volumeExponent ≤ T^volumeExponent :=
    Real.rpow_le_rpow hr.le hN (by norm_num [volumeExponent])
  have hv := hV.trans (reference_pow_le_of_outside p hp n hout)
  obtain ⟨small,low⟩ := lower p ((le_max_left T₁ T₂).trans ((le_max_right 1 _).trans hlarge))
    N hN hN' n hn
  have hHigh (l : ℕ) (hl : n ≤ l) :
      |diff (j+1) (lastShellMass p r) l| ≤ W*r^(-armExponent)/(r^volumeExponent)^(j+2) := by
    have H' := (higher p ((le_max_right T₁ T₂).trans ((le_max_right 1 _).trans hlarge))
      N hN hN' l (hn.trans hl)).2
    change |diff (j+1) (lastShellMass p r) l| ≤ W*r^(-shellVolumePower (j+1)) at H'
    simpa only [shellVolumePower_neg hr,mul_div_assoc,Nat.add_assoc] using H'
  have hLow : |diff j (lastShellMass p r) n| ≤ U₁*r^(-armExponent)/(r^volumeExponent)^(j+1) := by
    change |diff j (lastShellMass p r) n| ≤ U₁*r^(-shellVolumePower j) at low
    simpa only [shellVolumePower_neg hr,mul_div_assoc] using low
  have tails := finiteRadiusAt_dyadic p hK hc hN hN' (ordinary p hp)
  obtain ⟨Z,hZ,hZE,bound⟩ := terminal_eq9_of_clipped_tail p hr1 hK hC' (half_pos hc)
    hW hD (by omega : 0 < n) hk0 hk tails.arm tails.outer hLow hHigh
  have last : |diff j (lastShellMass p r) n| ≤
      Ctop*r^(-shellVolumePower j)*min 1 ((r^volumeExponent/(n:ℝ))^D) := by
    change Z = Ctop at hZE
    simpa only [hZE,shellVolumePower_neg hr,mul_div_assoc] using bound
  have full := fullVolumeDiff_outer_power p N j hn hD hC₁ htop
    (by norm_num [parameterExponent_eq]) hH hv gap hexp small last
  have ratio : T^volumeExponent ≠ 0 := (Real.rpow_pos_of_pos Th _).ne'
  have hratio : ((n:ℝ)/T^volumeExponent)^parameterExponent ≤
      ((n:ℝ)/r^volumeExponent)^parameterExponent :=
    Real.rpow_le_rpow (div_nonneg hn0.le (Real.rpow_nonneg Th.le _))
      (div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hr _) hV)
      (by norm_num [parameterExponent_eq])
  have hdecay : (1+((n:ℝ)/r^volumeExponent)^parameterExponent)^(-H) ≤
      (1+|cardinalityParameter n p|)^(-H) := by
    rw [abs_cardinalityParameter_eq_ratio p hp]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl hratio) (neg_nonpos.mpr hH)
  rw [scaledCardinalityDiff,abs_mul,abs_of_nonneg (Real.rpow_nonneg hn0.le _),
    show 1+sizeExponent+(j:ℝ) = armExponent/volumeExponent+(1+(j:ℝ)) by unfold sizeExponent; ring]
  exact full.trans (mul_le_mul_of_nonneg_left hdecay hA)

#print axioms nearReference_outside_cardinalityDecay

end KiwiLean.R404.Triangular

