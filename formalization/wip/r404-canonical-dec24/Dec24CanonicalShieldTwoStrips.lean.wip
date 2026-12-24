import KiwiLean.R404.Dec24CanonicalShieldClosedRSW
import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R404.Dec23ReflectedCircuits

/-! Simultaneous literal canonical shield tests from ordinary strip
windows in the two reflected Bernoulli laws. The same positive constant
works for every translated reservoir and for arbitrarily many shields. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RectPivotal
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

private theorem closed_rect_dimensions (_k l : ℕ) (i : ShieldClosedIndex) :
    2*l≤shieldRectW l i ∧ shieldRectW l i≤4*l ∧
      2*l≤shieldRectH l i ∧ shieldRectH l i≤12*l := by
  unfold shieldRectW shieldRectH
  split_ifs <;> omega

theorem canonicalShield_tests_of_two_strips {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m l J : ℕ}
    (H : StripWindow p q m) (dual : StripWindow (unitInterval.symm p) q m)
    (hq : q≤1) (hm : 1≤m) (hl : 20≤l) (hJ : 40≤J) (range : 12*l≤J*m) :
    let c := (q^(2*J+1))^4
    0<c ∧ c≤1 ∧
      (∀ j : ℤ, c ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l j) l).event) ∧
      (∀ (i : ShieldOpenIndex), i.1 ≠ 0 → c ≤ (siteLaw p).real (literalShieldBridgeTest l i).event) ∧
      c ≤ (siteLaw p).real (literalRootBridgeTest l).event ∧
      (∀ k j, j ∈ shieldClosedIndices (k+1) → c ≤ (siteLaw p).real (literalShieldClosedTest (k+1) l j).event) := by
  let a := q^(2*J+1)
  let c := a^4
  have ha : 0<a := pow_pos H.pos _
  have ha1 : a≤1 := pow_le_one₀ H.pos.le hq
  have hc : 0<c := pow_pos ha _
  have hca : c≤a := by
    change a^4≤a
    have H3 : a^3≤1 := pow_le_one₀ ha.le ha1
    calc a^4 = a*a^3 := by ring
         _ ≤ a*1 := mul_le_mul_of_nonneg_left H3 ha.le
         _ = a := mul_one _
  have bridgeRatio : 8*l≤J*(l/4) := (canonicalBridge_aspect hl).2.trans (Nat.mul_le_mul_right _ hJ)
  have bridgeRange : 8*l≤J*m := (by omega : 8*l≤12*l).trans range
  have circRange : 2*l≤J*m := (by omega : 2*l≤12*l).trans range
  have bridgeHeight := (canonicalBridge_aspect hl).1
  refine ⟨hc,hca.trans ha1,?_,?_,?_,?_⟩
  · intro j
    exact H.open_circuit hm (shieldCenter l j) hl (by omega) circRange
  · intro i hi
    exact hca.trans ((H.horizontal hm (8*i.2*(l:ℤ)) 0 (by omega) bridgeHeight bridgeRatio bridgeRange).trans
      (measureReal_mono (literalShieldBridge_of_horizontal i hi)))
  · exact hca.trans ((H.horizontal hm 0 0 (by omega) bridgeHeight bridgeRatio bridgeRange).trans
      (measureReal_mono (literalRootBridge_of_horizontal l)))
  · intro k i _
    obtain ⟨hwlo,hwhi,hhlo,hhhi⟩ := closed_rect_dimensions (k+1) l i
    let X := shieldRectX (k+1) l i
    let Y := shieldRectY l i
    let w := shieldRectW l i
    let h := shieldRectH l i
    have hw : 0<w := by omega
    have hh : 0<h := by omega
    have wrange : w≤J*m := hwhi.trans ((by omega : 4*l≤12*l).trans range)
    have hrange : h≤J*m := hhhi.trans range
    have wbase : 4*l≤J*(2*l) := by
      calc 4*l = 2*(2*l) := by omega
           _ ≤ J*(2*l) := Nat.mul_le_mul_right _ (by omega)
    have waspect : w≤J*h := hwhi.trans (wbase.trans (Nat.mul_le_mul_left J hhlo))
    have hbase : 12*l≤J*(2*l) := by
      calc 12*l = 6*(2*l) := by omega
           _ ≤ J*(2*l) := Nat.mul_le_mul_right _ (by omega)
    have haspect : h≤J*w := hhhi.trans (hbase.trans (Nat.mul_le_mul_left J hwlo))
    by_cases hi : i.1.val<2
    · have hM := (R398.Arm.local_horizontalRect X Y w h).measurableSet (axisRectangle_finite X Y w h)
      have flip := (Pivotal.measurePreserving_flipColors p).measureReal_preimage hM.nullMeasurableSet
      rw [←literalShieldClosed_horizontal hi]
      rw [flip]
      exact hca.trans (dual.horizontal hm X Y hw hh waspect wrange)
    · have hM := (R398.Arm.local_verticalRect X Y w h).measurableSet (axisRectangle_finite X Y w h)
      have flip := (Pivotal.measurePreserving_flipColors p).measureReal_preimage hM.nullMeasurableSet
      rw [←literalShieldClosed_vertical hi]
      rw [flip]
      exact hca.trans (dual.vertical hm X Y hh hw haspect hrange)

#print axioms canonicalShield_tests_of_two_strips
end KiwiLean.R404.Triangular.RectPivotal
end
