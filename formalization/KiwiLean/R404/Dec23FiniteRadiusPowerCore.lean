import KiwiLean.R404.TriangularSubcriticalLargeTail
import KiwiLean.R404.TriangularSupercriticalLargeTail
/-! Genuine finite escape bound, before the nearcritical vague law is
introduced. Statements and proofs are reexported by their original file. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BigOperators Topology
private theorem half_neg_power {u : ℝ} (hu : 0 < u) :
    (u/2)^(-armExponent) = (2:ℝ)^armExponent*u^(-armExponent) := by
  rw [Real.div_rpow hu.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    div_inv_eq_mul,mul_comm]

private theorem finiteRadius_power_of_small {p : Set.Icc (0:ℝ) 1}
    {u A : ℝ} (hu : 1 ≤ u) (hA : 0 ≤ A)
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ u →
      (siteLaw p).real (fullPlaneArm 0 L) ≤ A*(L:ℝ)^(-armExponent)) :
    (siteLaw p).real (terminalShell clusterRadius u) ≤ (A*2^armExponent)*u^(-armExponent) := by
  let L := ⌊u⌋₊
  have hu₀ : 0 < u := by linarith only [hu]
  have hL : 0 < L := (Nat.le_floor_iff hu₀.le).mpr (by simpa only [Nat.cast_one] using hu)
  have hLu : (L:ℝ) ≤ u := Nat.floor_le hu₀.le
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hF : u < (L:ℝ)+1 := Nat.lt_floor_add_one u
  have hHalf : u/2 ≤ (L:ℝ) := by linarith only [hL₁,hF]
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  have hSub : terminalShell clusterRadius u ⊆ fullPlaneArm 0 L := by
    rw [origin_fullPlaneArm_eq_radius hL]
    intro ω hω
    have H := (ENNReal.ofReal_le_ofReal hLu).trans hω.1
    rwa [ENNReal.ofReal_natCast] at H
  refine (measureReal_mono hSub).trans ((hArm L hL hLu).trans ?_)
  rw [mul_assoc,← half_neg_power hu₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hHalf
    (neg_nonpos.mpr ha)) hA

private theorem finiteRadius_exp_to_power {T u κ : ℝ} (hT : 0 < T) (hu : T ≤ u) (hκ : 0 < κ) :
    T^(-armExponent)*Real.exp (-(κ*(u/T))) ≤ κ⁻¹*u^(-armExponent) := by
  let s := u/T
  have hu₀ := hT.trans_le hu
  have hs₁ : 1 ≤ s := (le_div_iff₀ hT).mpr (by simpa only [one_mul] using hu)
  have hs : 0 < s := by linarith only [hs₁]
  have ha₁ : armExponent ≤ 1 := by norm_num [armExponent]
  have hUs : u = T*s := by dsimp [s]; field_simp [hT.ne']
  have hE : s^armExponent*Real.exp (-(κ*s)) ≤ κ⁻¹ := by
    have H := Real.add_one_le_exp (κ*s)
    have H₀ : κ*s ≤ Real.exp (κ*s) := by linarith only [H]
    have H₁ := mul_le_mul_of_nonneg_right H₀ (Real.exp_pos (-(κ*s))).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at H₁
    rw [← one_div]
    apply (le_div_iff₀ hκ).mpr
    have hS : s^armExponent ≤ s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs₁ ha₁
    have H₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hκ.le)
      (Real.exp_pos (-(κ*s))).le
    nlinarith only [H₁,H₂]
  have HE : T^(-armExponent) = u^(-armExponent)*s^armExponent := by
    rw [hUs,Real.mul_rpow hT.le hs.le,mul_assoc,Real.rpow_neg hs.le,inv_mul_cancel₀ (by positivity),mul_one]
  rw [HE,mul_assoc,mul_comm (κ⁻¹)]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

/-- Ordinary small-scale arm or rectangle estimates, in the exact
published lattice geometry. One of the three alternatives is
supplied at each parameter. -/
def FiniteRadiusPowerInputs (p : Set.Icc (0:ℝ) 1) (A B c : ℝ) : Prop :=
  (∀ L : ℕ, 0 < L → (siteLaw p).real (fullPlaneArm 0 L) ≤ A*(L:ℝ)^(-armExponent)) ∨
  ∃ T ≥ 1, SubcriticalTailInputs p T A B c ∨ SupercriticalTailInputs p T A B c

def finiteRadiusPowerConstant (A B c : ℝ) : ℝ :=
  A*2^armExponent+
    max (subcriticalLargeTailConstant A B c) (supercriticalLargeTailConstant A B c)/(c/8)

private theorem subcriticalLargeTailConstant_nonneg (A B c : ℝ) :
    0 ≤ subcriticalLargeTailConstant A B c := by
  exact (by positivity : 0 ≤ (8:ℝ)^armExponent*Real.exp c).trans (le_max_right _ _)

private theorem supercriticalLargeTailConstant_nonneg (A B c : ℝ) :
    0 ≤ supercriticalLargeTailConstant A B c := by
  exact (by positivity : 0 ≤ (8:ℝ)^armExponent*Real.exp c).trans (le_max_right _ _)

theorem finiteRadius_le_power_of_ordinary_inputs (p : Set.Icc (0:ℝ) 1) {u A B c : ℝ}
    (hu : 1 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (H : FiniteRadiusPowerInputs p A B c) :
    (siteLaw p).real (terminalShell clusterRadius u) ≤ finiteRadiusPowerConstant A B c*u^(-armExponent) := by
  have hu₀ : 0 < u := by linarith only [hu]
  have hCp : 0 ≤ max (subcriticalLargeTailConstant A B c) (supercriticalLargeTailConstant A B c)/(c/8) :=
    div_nonneg ((subcriticalLargeTailConstant_nonneg A B c).trans (le_max_left _ _)) (by positivity)
  have hb (h : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ u →
      (siteLaw p).real (fullPlaneArm 0 L) ≤ A*(L:ℝ)^(-armExponent)) :
      (siteLaw p).real (terminalShell clusterRadius u) ≤ finiteRadiusPowerConstant A B c*u^(-armExponent) :=
    (finiteRadius_power_of_small hu hA h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hCp) (by positivity))
  rcases H with hall | ⟨T,hT,h⟩
  · exact hb (fun L hL _ => hall L hL)
  have hT₀ : 0 < T := by linarith only [hT]
  by_cases hUT : u ≤ T
  · apply hb
    intro L hL hLu
    rcases h with h | h <;> exact h.inner_arm L hL (hLu.trans hUT)
  · have hTU : T ≤ u := (lt_of_not_ge hUT).le
    let C₀ := subcriticalLargeTailConstant A B c
    let C₁ := supercriticalLargeTailConstant A B c
    have hTail (D : ℝ) (hD : 0 ≤ D) (hMax : D ≤ max C₀ C₁)
        (hEst : (siteLaw p).real (terminalShell clusterRadius u) ≤
          D*T^(-armExponent)*Real.exp (-(c/8*(u/T)))) :
        (siteLaw p).real (terminalShell clusterRadius u) ≤ finiteRadiusPowerConstant A B c*u^(-armExponent) := by
      have HP := finiteRadius_exp_to_power hT₀ hTU (show 0<c/8 by positivity)
      calc
        _ ≤ D*(T^(-armExponent)*Real.exp (-(c/8*(u/T)))) := hEst.trans_eq (mul_assoc ..)
        _ ≤ D*((c/8)⁻¹*u^(-armExponent)) := mul_le_mul_of_nonneg_left HP hD
        _ ≤ (max C₀ C₁)*((c/8)⁻¹*u^(-armExponent)) := mul_le_mul_of_nonneg_right hMax (by positivity)
        _ = (max C₀ C₁/(c/8))*u^(-armExponent) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    rcases h with h | h
    · exact hTail C₀ (subcriticalLargeTailConstant_nonneg A B c) (le_max_left _ _)
        (subcritical_large_finiteRadius_tail hT hTU hA hB hc p h)
    · exact hTail C₁ (supercriticalLargeTailConstant_nonneg A B c) (le_max_right _ _)
        (supercritical_large_finiteRadius_tail hT hTU hA hB hc p h)

#print axioms finiteRadius_le_power_of_ordinary_inputs
end KiwiLean.R404.Triangular
end
