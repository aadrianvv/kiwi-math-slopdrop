import KiwiLean.R404.TriangularOrdinarySafeWindow
import KiwiLean.R404.TriangularFixedCircuitEq15
import KiwiLean.R404.TriangularFixedCircuitStripRSW

/-! Literal RSW supplies all growing-scale closed shields and strip
trials for §7(15). Only the bounded 20–79 closed-shield range is split
off as a finite site-law assertion. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular
open RectPivotal

theorem exists_eq15_window_of_ordinary_arms {K b M csmall : ℝ} (hM : 1 ≤ M)
    (hcsmall : 0 < csmall) :
    ∃ (lmin : ℕ) (c c₁ c₂ c₃ : ℝ), 0<c ∧ 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧
      ∀ {l : ℕ}, lmin ≤ l → ∀ {p : Set.Icc (0:ℝ) 1},
      |(p:ℝ)-1/2| *(l:ℝ) ^ (3/4:ℝ) ≤ 1 →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ) ∈ betweenCritical p ∪
        betweenCritical (unitInterval.symm p) → RectArmPower u l M) →
      (∀ t : ℕ, 20≤t → t<80 → ∀ z, csmall ≤ (siteLaw p).real (closedCircuitRSWEvent z t)) →
      (∀ L : ℕ, 0<L → L≤3*l →
        (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)) →
      (∀ L : ℕ, 0<L → L≤3*l →
        b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω}) →
      ∀ C : AnnularCandidate 0 l, FixedCircuitEq15Inputs C p K b c c₁ c₂ c₃ := by
  obtain ⟨Q,R₀,hQ,hR₀,Hcirc⟩ :=
    exists_circuit_lower_of_armWindow (Λ := 1) (B := 1) (A := 1)
      (by norm_num) hM (by norm_num) (by norm_num)
  obtain ⟨c₁,c₂,c₃,R₁,h₁,h₂,h₃,hR₁,Hstrip⟩ :=
    exists_fixedReservoirTests_of_armWindow (Λ := 1) (B := 1) (A := 1)
      (by norm_num) hM (by norm_num) (by norm_num)
  let lmin : ℕ := max 80 (max ⌈R₀⌉₊ ⌈R₁⌉₊)
  refine ⟨lmin,min csmall Q,c₁,c₂,c₃,lt_min hcsmall hQ,h₁,h₂,h₃,?_⟩
  intro l hl p hp hRect hSmall hUpper hLower C
  have hl₈₀ : 80 ≤ l := (le_max_left _ _).trans hl
  have hl' : 0 < l := by omega
  have hR : R₀ ≤ (l:ℝ) := (Nat.le_ceil R₀).trans (by
    exact_mod_cast ((le_max_left ⌈R₀⌉₊ ⌈R₁⌉₊).trans (le_max_right 80 _)).trans hl)
  have hR' : R₁ ≤ (l:ℝ) := (Nat.le_ceil R₁).trans (by
    exact_mod_cast ((le_max_right ⌈R₀⌉₊ ⌈R₁⌉₊).trans (le_max_right 80 _)).trans hl)
  have hnear : |(p:ℝ)-1/2| ≤ 1*(l:ℝ)^(-(3/4:ℝ)) := by
    have H := (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hl') (3/4:ℝ))).mpr hp
    simpa [Real.rpow_neg (by positivity : 0 ≤ (l:ℝ)), one_div] using H
  have hRect' (u : Set.Icc (0:ℝ) 1) (hu : (u:ℝ) ∈ betweenCritical p ∪
      betweenCritical (unitInterval.symm p)) : RectArmPower u ⌊1*(l:ℝ)⌋₊ M := by
    simpa using hRect u hu
  have shield (t : ℕ) (ht : 20 ≤ t) (htl : t ≤ l) (z : Site) :
      min csmall Q ≤ (siteLaw p).real (closedCircuitRSWEvent z t) := by
    by_cases h : t < 80
    · exact (min_le_left _ _).trans (hSmall t ht h z)
    · have hq := (Hcirc hR hnear hRect' z (t/4) (by omega)
        (by simpa only [one_mul] using (show ((t/4:ℕ):ℝ) ≤ l by exact_mod_cast (show t/4≤l by omega)))).2
      exact (min_le_right _ _).trans
        (hq.trans (measureReal_mono (closedShortcutCircuit_quarter_subset_RSW z t) (measure_ne_top _ _)))
  refine ⟨⟨fun L hL hLl => hUpper L hL (by omega),fun L hL hLl => hLower L hL (by omega),
    fun t ht htl z => shield t ht (by omega) z, ?_⟩,
    fun z => shield l (by omega) le_rfl z,hUpper, hLower (3*l) (by omega) le_rfl⟩
  exact Hstrip hR' hnear (fun u hu => hRect' u (Set.mem_union_left _ hu)) (by simp) C

#print axioms exists_eq15_window_of_ordinary_arms
end KiwiLean.R404.Triangular
