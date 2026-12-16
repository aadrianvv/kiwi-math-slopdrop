import KiwiLean.R404.TriangularSupercriticalCrossing

/-! R404 PROOF §4 (8), supercritical large radii on the actual
triangular lattice. The deterministic exterior separation and
the inner/exterior probability multiplication are both proved.
The external inputs are only a one-arm power bound until T and
a short-direction rectangle-crossing exponential bound for the
closed color. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

structure SupercriticalTailInputs (p : Set.Icc (0 : ℝ) 1) (T A B c : ℝ) : Prop where
  inner_arm : ∀ L : ℕ, 0 < L → (L : ℝ) ≤ T →
    (siteLaw p).real (fullPlaneArm 0 L) ≤ A * (L : ℝ)^(-armExponent)
  closed_rectangle : ∀ s : ℕ, 0 < s →
    (siteLaw p).real (wideClosedCrossing s) ≤ B * Real.exp (-(c*((s : ℝ)/T)))

def supercriticalLargeTailConstant (A B c : ℝ) : ℝ :=
  max ((4*A*(32 : ℝ)^armExponent*B) / (1-Real.exp (-(c/8))))
    ((8 : ℝ)^armExponent * Real.exp c)

private theorem exists_dyadicFour_le_lt {s r : ℕ} (hs : 0 < s) (hr : 4*s ≤ r) :
    ∃ k : ℕ, 4*(s*2^k) ≤ r ∧ r < 8*(s*2^k) := by
  have hex : ∃ k : ℕ, r < 8*(s*2^k) :=
    ⟨r,r.lt_two_pow_self.trans_le (by
      have hh := Nat.mul_le_mul_right (2^r) (show 1 ≤ s by omega)
      simp only [one_mul] at hh
      omega)⟩
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex⟩
  cases hk : k with
  | zero => simpa only [pow_zero,mul_one] using hr
  | succ j =>
    have hj : j < Nat.find hex := by change j < k; omega
    have hu := le_of_not_gt (Nat.find_min hex hj)
    rw [pow_succ]
    linarith only [hu,show 4*(s*(2^j*2)) = 8*(s*2^j) by ring]

private theorem terminalShell_subset_dyadicFour {s : ℕ} {u : ℝ}
    (hs : 0 < s) (hSu : ((4*s : ℕ) : ℝ) ≤ u) :
    terminalShell clusterRadius u ⊆ ⋃ k : ℕ, radialShell clusterRadius ((4*(s*2^k) : ℕ) : ℝ) := by
  intro ω hω
  have hL : ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω := by
    have hh := (ENNReal.ofReal_le_ofReal hSu).trans hω.1
    rwa [ENNReal.ofReal_natCast] at hh
  obtain ⟨b,_,hB⟩ := (le_clusterRadius_iff_hitsLayer (by omega : 0 < 4*s)).mp hL
  obtain ⟨a,_,hRad⟩ := exists_siteRadius_eq_finite_clusterRadius hω.2
    ⟨b,mem_originCluster_iff_walk.mpr (hB.mono Set.inter_subset_left)⟩
  rw [hRad] at hL
  have hr : 4*s ≤ siteRadius a := by exact_mod_cast hL
  obtain ⟨k,hk₁,hk₂⟩ := exists_dyadicFour_le_lt hs hr
  refine Set.mem_iUnion.mpr ⟨k,?_⟩
  rw [radialShell_four_mul_cast]
  change ((4*(s*2^k) : ℕ) : ℝ≥0∞) ≤ clusterRadius ω ∧
    clusterRadius ω < ((8*(s*2^k) : ℕ) : ℝ≥0∞)
  rw [hRad]
  exact ⟨by exact_mod_cast hk₁,by exact_mod_cast hk₂⟩

private theorem measureReal_terminalShell_le_geometric {p : Set.Icc (0 : ℝ) 1}
    {s : ℕ} {u C q : ℝ} (hs : 0 < s) (hSu : ((4*s : ℕ) : ℝ) ≤ u)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ k : ℕ, (siteLaw p).real (radialShell clusterRadius ((4*(s*2^k) : ℕ) : ℝ)) ≤ C*q^k) :
    (siteLaw p).real (terminalShell clusterRadius u) ≤ C/(1-q) := by
  let S := fun k : ℕ => radialShell clusterRadius ((4*(s*2^k) : ℕ) : ℝ)
  let μ := siteLaw p
  have H := (hasSum_geometric_of_lt_one hq hq₁).mul_left C
  have hg (k : ℕ) : 0 ≤ C*q^k := mul_nonneg hC (pow_nonneg hq _)
  have he (k : ℕ) : μ (S k) ≤ ENNReal.ofReal (C*q^k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S k))]
    exact ENNReal.ofReal_le_ofReal (h k)
  have hE : μ (terminalShell clusterRadius u) ≤ ENNReal.ofReal (C/(1-q)) := calc
    _ ≤ μ (⋃ k, S k) := measure_mono (terminalShell_subset_dyadicFour hs hSu)
    _ ≤ ∑' k, μ (S k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (C*q^k) := ENNReal.tsum_le_tsum he
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hg H.summable,H.tsum_eq,div_eq_mul_inv]
  have hDen : 0 < 1-q := sub_pos.mpr hq₁
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hC hDen.le))

theorem supercritical_large_finiteRadius_tail {T A B c u : ℝ}
    (hT : 1 ≤ T) (hU : T ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (p : Set.Icc (0 : ℝ) 1) (H : SupercriticalTailInputs p T A B c) :
    (siteLaw p).real (terminalShell clusterRadius u) ≤
      supercriticalLargeTailConstant A B c * T^(-armExponent) * Real.exp (-(c/8*(u/T))) := by
  have hT' : 0 < T := by linarith
  have hu : 0 < u := hT'.trans_le hU
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  have hq : 0 ≤ Real.exp (-(c/8)) := (Real.exp_pos _).le
  have hq₁ : Real.exp (-(c/8)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hDen : 0 < 1 - Real.exp (-(c/8)) := sub_pos.mpr hq₁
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
    let C := (4*A*(32 : ℝ)^armExponent*B)*T^(-armExponent)*Real.exp (-(c/8*(u/T)))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hSeries (k : ℕ) :
        (siteLaw p).real (radialShell clusterRadius ((4*(s*2^k) : ℕ) : ℝ)) ≤
          C * (Real.exp (-(c/8)))^k := by
      have hsK : s ≤ s*2^k := Nat.le_mul_of_pos_right _ (by positivity)
      have hCross : (siteLaw p).real (wideClosedCrossing (s*2^k)) ≤
          B * (Real.exp (-(c/8*(u/T))) * (Real.exp (-(c/8)))^k) := by
        refine (H.closed_rectangle _ (hs.trans_le hsK)).trans (mul_le_mul_of_nonneg_left ?_ hB)
        rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
        have hK : 1+(k : ℝ) ≤ (2 : ℝ)^k := by
          exact_mod_cast (show 1+k ≤ 2^k by simpa only [Nat.succ_eq_add_one,Nat.add_comm] using Nat.succ_le_of_lt k.lt_two_pow_self)
        have hbase : c/8*(u/T) ≤ c*((s : ℝ)/T) := by
          have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsU hT'.le) hc.le
          rwa [show c*(u/8/T) = c/8*(u/T) by ring] at hh
        have hbase' : c/8 ≤ c*((s : ℝ)/T) := by
          have hUT : 1 ≤ u/T := (le_div_iff₀ hT').mpr (by simpa using hU)
          exact (by nlinarith only [mul_nonneg (show 0 ≤ c/8 by positivity) (sub_nonneg.mpr hUT)] :
            c/8 ≤ c/8*(u/T)).trans hbase
        have hProd := mul_le_mul_of_nonneg_left hK (show 0 ≤ c*((s : ℝ)/T) by positivity)
        have hProd' := mul_le_mul_of_nonneg_right hbase' (show 0 ≤ (k : ℝ) by positivity)
        push_cast
        rw [show -(c/8*(u/T)) + (k : ℝ)* -(c/8) = -(c/8*(u/T)+c/8*k) by ring]
        apply neg_le_neg
        calc
          _ ≤ c*((s : ℝ)/T) + c*((s : ℝ)/T)*k := add_le_add hbase hProd'
          _ = c*((s : ℝ)/T)*(1+k) := by ring
          _ ≤ c*((s : ℝ)/T)*(2 : ℝ)^k := hProd
          _ = _ := by ring
      refine (measureReal_finiteShell_le_four_arm_mul_closedCrossing hL (hLs.trans_le hsK) p).trans ?_
      calc
        _ ≤ (4*(A*((32 : ℝ)^armExponent*T^(-armExponent)))) *
              (B * (Real.exp (-(c/8*(u/T))) * (Real.exp (-(c/8)))^k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hArm (by norm_num)) hCross measureReal_nonneg (by positivity)
        _ = _ := by unfold C; ring
    refine (measureReal_terminalShell_le_geometric hs h4 hC hq hq₁ hSeries).trans ?_
    calc
      _ = ((4*A*(32 : ℝ)^armExponent*B)/(1-Real.exp (-(c/8)))) *
          T^(-armExponent) * Real.exp (-(c/8*(u/T))) := by unfold C; ring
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

#print axioms supercritical_large_finiteRadius_tail

end KiwiLean.R404.Triangular
