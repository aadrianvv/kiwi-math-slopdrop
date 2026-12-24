import KiwiLean.R404.Dec23OpenBiasInterval

import KiwiLean.R404.Dec23PhysicalStripBridge
import KiwiLean.R404.Dec23PhysicalStripRusso
import KiwiLean.R404.TriangularReservoirStripContraction

/-! Uniform strip trials at all allowed scales simultaneously. The
outputs use the literal finite bit support of the prescribed-reservoir
contraction, with no first-order changes to its sampling law. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

def ReservoirTrialLower (p : Set.Icc (0:ℝ) 1) (t : ℕ) (column : ℤ)
    (peak z : Site) (c₁ c₂ c₃ : ℝ) : Prop :=
  let S := stripTrialDomain t column peak
  c₁ ≤ (colorsOnLaw S p).real (smallCircuitTrial S z t) ∧
  c₂ ≤ (colorsOnLaw S p).real (largeCircuitTrial S peak t) ∧
  c₃ ≤ (colorsOnLaw S p).real (bridgeWalkTrial S peak z t)

theorem exists_reservoirTests_of_armWindow {Λ K B A : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K)
    (B0 : 0<B) (_A0 : 0<A) :
    ∃ c₁ c₂ c₃ R₀ : ℝ, 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R →
      ∀ {p : Set.Icc (0:ℝ) 1}, |(p:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u ⌊B*R⌋₊ K) →
      ∀ {t : ℕ}, 20≤t → (t:ℝ)≤A*R → ∀ (column : ℤ) (peak z : Site),
      |peak.1-column|≤2*(t:ℤ) → latticeDist peak z≤5*t →
      ReservoirTrialLower p t column peak z c₁ c₂ c₃ := by
  obtain ⟨δ,q,δ0,q0,_dB,H⟩ := record_stripWindow_scale Λ0 K1 B0
  let J := max 100 ⌈44*A/δ⌉₊
  let R₀ : ℝ := 2/δ
  let a := q^(2*J+1)
  have ap : 0<a := pow_pos q0 _
  refine ⟨a^4,a^4,a,R₀,by positivity,by positivity,ap,by positivity,?_⟩
  intro R hR p near arms t ht tR column peak z hcol hclose
  have two : 2≤δ*R := by
    have H := (div_le_iff₀ δ0).mp hR
    linarith only [H]
  have R0 : 0<R := (show 0<R₀ by unfold R₀; positivity).trans_le hR
  have δR0 : 0≤δ*R := mul_nonneg δ0.le R0.le
  let m := ⌊δ*R⌋₊
  have m1 : 1≤m := (Nat.le_floor_iff δR0).mpr (by norm_num; linarith only [two])
  have lowerM : δ*R/2≤(m:ℝ) := by
    have f : δ*R < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [f,two]
  have jδ : 44*A≤(J:ℝ)*δ := (div_le_iff₀ δ0).mp
    ((Nat.le_ceil (44*A/δ)).trans (by exact_mod_cast (le_max_right 100 ⌈44*A/δ⌉₊)))
  have casts : 22*(t:ℝ)≤(J:ℝ)*(m:ℝ) := by
    calc
      _ ≤ 22*(A*R) := mul_le_mul_of_nonneg_left tR (by norm_num)
      _ = (44*A)*R/2 := by ring
      _ ≤ ((J:ℝ)*δ)*R/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right jδ R0.le) (by norm_num)
      _ = (J:ℝ)*(δ*R/2) := by ring
      _ ≤ (J:ℝ)*(m:ℝ) := mul_le_mul_of_nonneg_left lowerM (Nat.cast_nonneg _)
  have range : 22*t≤J*m := by exact_mod_cast casts
  exact (H (show 1≤δ*R by linarith only [two]) near arms).reservoirTests
    m1 ht (le_max_left _ _) range column peak z hcol hclose

theorem StripWindow.chosen_reservoirTests {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) {l t J : ℕ}
    (ht20 : 20≤t) (ht : 0<t) (h : 1200*t≤l) (hJ : 100≤J) (range : 22*t≤J*m)
    (C : AnnularCandidate 0 l) (j : Fin (reservoirStripCount l t)) :
    let d := C.chosenReservoirStrip ht h j
    let a := q^(2*J+1)
    ReservoirTrialLower p t (reservoirStripCenter j) d.peak d.center (a^4) (a^4) a :=
  let d := C.chosenReservoirStrip ht h j
  H.reservoirTests hm ht20 hJ range (reservoirStripCenter j) d.peak d.center d.peakInColumn d.centerClose

theorem exists_fixedReservoirTests_of_armWindow {Λ K B A : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K)
    (B0 : 0<B) (A0 : 0<A) :
    ∃ c₁ c₂ c₃ R₀ : ℝ, 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R →
      ∀ {p : Set.Icc (0:ℝ) 1}, |(p:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u ⌊B*R⌋₊ K) →
      ∀ {l : ℕ}, (l:ℝ)≤A*R → ∀ C : AnnularCandidate 0 l,
      ∀ (t : ℕ), 20≤t → ∀ (ht : 0<t) (h : 1200*t≤l) (j : Fin (reservoirStripCount l t)),
      let d := C.chosenReservoirStrip ht h j
      let S := stripTrialDomain t (reservoirStripCenter j) d.peak
      c₁ ≤ (colorsOnLaw S p).real (smallCircuitTrial S d.center t) ∧
      c₂ ≤ (colorsOnLaw S p).real (largeCircuitTrial S d.peak t) ∧
      c₃ ≤ (colorsOnLaw S p).real (bridgeWalkTrial S d.peak d.center t) := by
  obtain ⟨c₁,c₂,c₃,R₀,h₁,h₂,h₃,h₀,H⟩ := exists_reservoirTests_of_armWindow Λ0 K1 B0 A0
  refine ⟨c₁,c₂,c₃,R₀,h₁,h₂,h₃,h₀,?_⟩
  intro R hR p near arms l hl C t ht20 ht h j
  let d := C.chosenReservoirStrip ht h j
  have tL : (t:ℝ)≤l := by exact_mod_cast (show t≤l by omega)
  exact H hR near arms ht20 (tL.trans hl) _ d.peak d.center d.peakInColumn d.centerClose

#print axioms exists_reservoirTests_of_armWindow
#print axioms StripWindow.chosen_reservoirTests
#print axioms exists_fixedReservoirTests_of_armWindow

end
end KiwiLean.R404.Triangular.RectPivotal

