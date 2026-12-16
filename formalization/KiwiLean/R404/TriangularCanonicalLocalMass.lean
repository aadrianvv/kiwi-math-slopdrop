import KiwiLean.R404.TriangularFixedCircuitLargeMassRSW
import KiwiLean.R404.TriangularFixedCircuitEq15
import KiwiLean.R404.TriangularOrdinaryRecordRow

/-! The two §7 exact local-law suppliers, in the uniform bounded-window
form consumed by the ordinary canonical record construction of §9. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular
open RectPivotal

theorem exists_canonical_marginal_tail {K b M : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hM : 1 ≤ M)
    (A : ℝ) :
    ∃ (lmin : ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧
      ∀ {l : ℕ}, lmin ≤ l → ∀ {p : Set.Icc (0:ℝ) 1},
      |(p:ℝ)-1/2| *(l:ℝ)^(3/4:ℝ) ≤ 1 →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ) ∈ betweenCritical p → RectArmPower u l M) →
      (∀ (y : Site) (L : ℕ), 0<L → L≤3*l →
        (siteLaw p).real (fullPlaneArm y L) ≤ K*(L:ℝ)^(-armExponent)) →
      (∀ (y : Site) (L : ℕ), 0<L → L≤3*l →
        b*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm y L)) →
      ∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        δ ≤ siteLaw p {ω | 4*A*(l:ℝ)^volumeExponent ≤ (C.recenter.fixedInteriorCount seed ω:ℝ)} := by
  obtain ⟨m,c,R₀,hc,hR₀,H⟩ :=
    exists_fixedInterior_large_mass_of_armWindow (Λ := 1) (Bscale := 1) (A := 1)
      hK hb (by norm_num) hM (by norm_num) (by norm_num) (4*A)
  let lmin : ℕ := max (⌈R₀⌉₊) (4000*(m+1))
  refine ⟨lmin,ENNReal.ofReal c,by simp [hc.not_ge],?_⟩
  intro l hl p hp hRect hUpper hLower center C seed hs
  have hl₀ : 4000*(m+1) ≤ l := (le_max_right _ _).trans hl
  have hl' : 0 < l := by omega
  have hR : R₀ ≤ (l:ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast (le_max_left _ _).trans hl)
  have hnear : |(p:ℝ)-1/2| ≤ 1*(l:ℝ)^(-(3/4:ℝ)) := by
    have H := (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hl') (3/4:ℝ))).mpr hp
    simpa [Real.rpow_neg (by positivity : 0 ≤ (l:ℝ)), one_div] using H
  have hm : ∀ u : Set.Icc (0:ℝ) 1, (u:ℝ) ∈ betweenCritical p →
      RectArmPower u ⌊1*(l:ℝ)⌋₊ M := by simpa using hRect
  let z : Site := ((l:ℤ)+1,0)
  have h0 : 0 ∉ boxAround z l := by
    rw [boxAround_eq_prod]
    intro HH
    have hh := HH.1.1
    change (l:ℤ)+1-(l:ℤ) ≤ 0 at hh
    omega
  let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
  have hz : (0:ℝ) < 100*((m+1:ℕ):ℝ) := by positivity
  have ht : t ≤ l := Nat.floor_le_of_le (by
    apply div_le_self (by positivity)
    have : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos m)
    linarith)
  have ht' : 0 < t := by
    apply Nat.le_floor
    rw [Nat.cast_one,le_div_iff₀ hz,one_mul]
    have HH : (4000:ℝ)*((m+1:ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast hl₀
    linarith
  have J := H hR hnear hm l hl₀ (by simp) C.recenter hs z h0
    (fun y L hL hLt => hUpper y L hL (hLt.trans (Nat.mul_le_mul_left 3 ht)))
    (fun y => hLower y (3*t) (by omega) (Nat.mul_le_mul_left 3 ht))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr J

theorem exists_canonical_marginal_frequency {K b c c₁ c₂ c₃ : ℝ}
    (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    ∃ α > 0, ∃ D ≥ 1, ∀ {l : ℕ}, 24000 ≤ l → ∀ (p : Set.Icc (0:ℝ) 1),
      (1/4:ℝ) ≤ (p:ℝ) → (1/4:ℝ) ≤ 1-(p:ℝ) →
      ∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
        FixedCircuitEq15Inputs C.recenter p K b c c₁ c₂ c₃ →
        ∀ u, |u| ≤ Real.pi*(l:ℝ)^volumeExponent →
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
            1-α*min (u^2) 1 ∧
          ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
            recordDecay α D u := by
  obtain ⟨α,hα,D,hD,H⟩ := exists_fixedInterior_eq15 hK hb hc
    (show (0:ℝ) < 1/4 by norm_num) h₁ h₂ h₃
  refine ⟨α,hα,D,hD,?_⟩
  intro l hl p hp hp' center C seed hs hEq u hu
  exact H hl C.recenter hs p hp hp' hEq u hu

#print axioms exists_canonical_marginal_tail
#print axioms exists_canonical_marginal_frequency
end KiwiLean.R404.Triangular
