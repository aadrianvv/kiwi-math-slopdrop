import KiwiLean.R400.GoldbergTraceTenWithStripBounds
import KiwiLean.R400.FixedMarkedFactorization

/-!
# Exact geometric data of the original one-zero / two-one counts

Convert the original analytic multiplicity sums 1 and 2 to the existing
three-distinct-mark structure, or find one double 1-point. These are
exhaustive descriptions of the same candidate. No minimizer is selected
and neither branch is excluded here.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergFixedMarkShape

open Set Metric FixedMarkedFactorization
noncomputable section

/-- The companion branch in which the two 1-points counted with
multiplicity coincide, with the exact surviving positions and orders. -/
structure CoalescedOneData (R : ℝ) (f : ℂ → ℂ) (a b : ℂ) : Prop where
  radius : 39 < R
  analytic : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)
  markA : ‖a‖ ≤ 1
  markB : ‖b‖ ≤ 1
  ab : a ≠ b
  zeros : ∀ z ∈ ball (0 : ℂ) R, f z = 0 ↔ z = a
  ones : ∀ z ∈ ball (0 : ℂ) R, f z = 1 ↔ z = b
  simpleZero : analyticOrderAt f a = 1
  doubleOne : analyticOrderAt (fun z => f z - 1) b = 2

private theorem order_finite {R : ℝ} {f : ℂ → ℂ} {q z : ℂ}
    (analytic : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hq : q ∈ ball (0 : ℂ) R) (qn : f q ≠ 0) (hz : z ∈ ball (0 : ℂ) R) :
    analyticOrderAt f z ≠ ⊤ := by
  have qOrder := (analytic q hq).analyticOrderAt_eq_zero.mpr qn
  exact analytic.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) R).isPreconnected
    hq hz (by simpa only [qOrder] using (show (0 : ℕ∞) ≠ ⊤ by simp))

private theorem order_nat_pos {f : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ f z) (zero : f z = 0)
    (finite : analyticOrderAt f z ≠ ⊤) :
    0 < analyticOrderNatAt f z := by
  have cast := Nat.cast_analyticOrderNatAt finite
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at cast
  exact (analytic.analyticOrderAt_eq_zero.mp cast.symm) zero

private theorem order_from_nat {f : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (finite : analyticOrderAt f z ≠ ⊤) (nOrder : analyticOrderNatAt f z = n) :
    analyticOrderAt f z = n := by
  rw [← Nat.cast_analyticOrderNatAt finite, nOrder]

private theorem simple_deriv {f : ℂ → ℂ} {z : ℂ}
    (analytic : AnalyticAt ℂ f z) (order : analyticOrderAt f z = 1) :
    deriv f z ≠ 0 := by
  have derivativeOrder : analyticOrderAt (deriv f) z = 0 :=
    analyticOrderAt_deriv_of_pos (n := 0) analytic (by simpa only [Nat.cast_zero, zero_add] using order)
  exact analytic.deriv.analyticOrderAt_eq_zero.mp derivativeOrder

private theorem not_same_of_marks {f : ℂ → ℂ} {a b : ℂ} (az : f a = 0) (bo : f b = 1) : a ≠ b := by
  intro e
  exact zero_ne_one (az.symm.trans ((congrArg f e).trans bo))

private theorem card_le_weight {s : Finset ℂ} {w : ℂ → ℕ}
    (pos : ∀ a ∈ s, 0 < w a) : s.card ≤ ∑ a ∈ s, w a := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun a ha => Nat.succ_le_of_lt (pos a ha))

/-- The exact fixed-count candidate is either the existing distinct-mark
data used in Schiffer's argument, or it has a single double 1-point. -/
theorem recover_fixed_mark_shape {R : ℝ} {f : ℂ → ℂ} {marks : Finset ℂ}
    (large : 39 < R) (analytic : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (exactMarks : ∀ z, z ∈ marks ↔ z ∈ ball (0 : ℂ) R ∧ (f z = 0 ∨ f z = 1))
    (unit : ∀ z ∈ marks, ‖z‖ ≤ 1)
    (zeroTotal : (∑ z ∈ marks, goldbergZeroMultiplicity f z) = 1)
    (oneTotal : (∑ z ∈ marks, goldbergOneMultiplicity f z) = 2) :
    (∃ a b c, MarkedData R f a b c) ∨ (∃ a b, CoalescedOneData R f a b) := by
  classical
  let Z := marks.filter (fun v => f v = 0)
  let O := marks.filter (fun v => f v = 1)
  let g := fun z => f z - 1
  have ag : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := fun z hz => (analytic z hz).sub analyticAt_const
  have zFiber (v : ℂ) : v ∈ Z ↔ v ∈ ball (0 : ℂ) R ∧ f v = 0 := by
    change v ∈ marks.filter _ ↔ _
    rw [Finset.mem_filter, exactMarks v]
    tauto
  have oFiber (v : ℂ) : v ∈ O ↔ v ∈ ball (0 : ℂ) R ∧ f v = 1 := by
    change v ∈ marks.filter _ ↔ _
    rw [Finset.mem_filter, exactMarks v]
    tauto
  have massZ : (∑ v ∈ Z, analyticOrderNatAt f v) = 1 := by
    simpa only [Z, Finset.sum_filter, goldbergZeroMultiplicity] using zeroTotal
  have massO : (∑ v ∈ O, analyticOrderNatAt g v) = 2 := by
    simpa only [g, O, Finset.sum_filter, goldbergOneMultiplicity] using oneTotal
  have zNE : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => by simp [eq] at massZ)
  have oNE : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => by simp [eq] at massO)
  have zCardPos : 0 < Z.card := Finset.card_pos.mpr zNE
  have oCardPos : 0 < O.card := Finset.card_pos.mpr oNE
  obtain ⟨qz, hqz⟩ := zNE
  obtain ⟨qo, hqo⟩ := oNE
  have qzData := (zFiber qz).mp hqz
  have qoData := (oFiber qo).mp hqo
  have zFinite (v : ℂ) (hv : v ∈ Z) : analyticOrderAt f v ≠ ⊤ :=
    order_finite analytic qoData.1 (by rw [qoData.2]; exact one_ne_zero) ((zFiber v).mp hv).1
  have oFinite (v : ℂ) (hv : v ∈ O) : analyticOrderAt g v ≠ ⊤ :=
    order_finite ag qzData.1 (by simp [g, qzData.2]) ((oFiber v).mp hv).1
  have zPos (v : ℂ) (hv : v ∈ Z) : 0 < analyticOrderNatAt f v := by
    obtain ⟨inside, root⟩ := (zFiber v).mp hv
    exact order_nat_pos (analytic v inside) root (zFinite v hv)
  have oPos (v : ℂ) (hv : v ∈ O) : 0 < analyticOrderNatAt g v := by
    obtain ⟨inside, root⟩ := (oFiber v).mp hv
    exact order_nat_pos (ag v inside) (sub_eq_zero.mpr root) (oFinite v hv)
  have cardZ := card_le_weight zPos
  have cardO := card_le_weight oPos
  rw [massZ] at cardZ
  rw [massO] at cardO
  have oneZ : Z.card = 1 := by omega
  have oCount : O.card = 1 ∨ O.card = 2 := by omega
  obtain ⟨a, zSingle⟩ := Finset.card_eq_one.mp oneZ
  have aZ : a ∈ Z := by simp only [zSingle, Finset.mem_singleton]
  have aData := (zFiber a).mp aZ
  have aOrder : analyticOrderAt f a = 1 := order_from_nat (zFinite a aZ)
    (by simpa only [zSingle, Finset.sum_singleton] using massZ)
  have aBound : ‖a‖ ≤ 1 := unit a ((exactMarks a).mpr ⟨aData.1, Or.inl aData.2⟩)
  have aDeriv := simple_deriv (analytic a aData.1) aOrder
  have zeros (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : f z = 0 ↔ z = a := by
    have eq : z ∈ Z ↔ f z = 0 := (zFiber z).trans (and_iff_right hz)
    rw [zSingle, Finset.mem_singleton] at eq
    exact eq.symm
  have oBound (v : ℂ) (hv : v ∈ O) : ‖v‖ ≤ 1 := by
    obtain ⟨inside, hit⟩ := (oFiber v).mp hv
    exact unit v ((exactMarks v).mpr ⟨inside, Or.inr hit⟩)
  have oDeriv (v : ℂ) (hv : v ∈ O) (head : analyticOrderNatAt g v = 1) : deriv f v ≠ 0 := by
    have same : deriv g v = deriv f v := deriv_sub_const (f := f) 1
    rw [← same]
    exact simple_deriv (ag v ((oFiber v).mp hv).1) (order_from_nat (oFinite v hv) head)
  rcases oCount with single | pair
  · right
    obtain ⟨b, oSingle⟩ := Finset.card_eq_one.mp single
    have bO : b ∈ O := by simp only [oSingle, Finset.mem_singleton]
    have bData := (oFiber b).mp bO
    have bOrder : analyticOrderAt g b = 2 := order_from_nat (oFinite b bO)
      (by simpa only [oSingle, Finset.sum_singleton] using massO)
    have ones (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : f z = 1 ↔ z = b := by
      have eq : z ∈ O ↔ f z = 1 := (oFiber z).trans (and_iff_right hz)
      rw [oSingle, Finset.mem_singleton] at eq
      exact eq.symm
    exact ⟨a, b, large, analytic, aBound, oBound b bO, not_same_of_marks aData.2 bData.2,
      zeros, ones, aOrder, bOrder⟩
  · left
    obtain ⟨b, c, bc, oPair⟩ := Finset.card_eq_two.mp pair
    have bO : b ∈ O := by simp [oPair]
    have cO : c ∈ O := by simp [oPair]
    have bData := (oFiber b).mp bO
    have cData := (oFiber c).mp cO
    have total : analyticOrderNatAt g b + analyticOrderNatAt g c = 2 := by
      simpa [oPair, bc] using massO
    have bPos := oPos b bO
    have cPos := oPos c cO
    have bDeriv := oDeriv b bO (by omega)
    have cDeriv := oDeriv c cO (by omega)
    have ones (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : f z = 1 ↔ z = b ∨ z = c := by
      have eq : z ∈ O ↔ f z = 1 := (oFiber z).trans (and_iff_right hz)
      rw [oPair, Finset.mem_insert, Finset.mem_singleton] at eq
      exact eq.symm
    exact ⟨a, b, c, large, analytic, aBound, oBound b bO, oBound c cO,
      not_same_of_marks aData.2 bData.2, not_same_of_marks aData.2 cData.2, bc,
      zeros, ones, aDeriv, bDeriv, cDeriv⟩

end
end KiwiLean.R400.GoldbergFixedMarkShape

#print axioms KiwiLean.R400.GoldbergFixedMarkShape.recover_fixed_mark_shape
