import KiwiLean.R007.ExactFiveEarlySuffice
import KiwiLean.R007.PairedChargeBridge
/-! Genuine finite low-law factorization for the two-area endpoint.
Both sides integrate against two copies of ONE three-coordinate
entrance law (tolerance, favorable area, unfavorable area).
Within a triple no independence is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal
abbrev EarlyWingMark := ℝ×ℕ×ℕ
def earlyTriple {L:ℕ}(lp:0<L)(x:ArrayPair L):EarlyWingMark:=
  (cutTolerance lp (contrastRow x),arrayMass x.1,arrayMass x.2)
def pooledEarly (z:EarlyWingMark×EarlyWingMark):EarlyRecord5:=
  ((z.1.1,z.2.1),(z.1.2.1+z.2.2.2,z.1.2.2+z.2.2.1),(z.1.2.1:ℤ)-z.1.2.2)
def earlyLaw (q:Tilt){L:ℕ}(lp:0<L):Measure EarlyWingMark:=
  (pairLaw q L).map (earlyTriple lp)

theorem oriented_early_law (q:Tilt)(L:ℕ):
    MeasurePreserving (@orientFour L) ((pairLaw q L).prod (pairLaw q L)) ((pairLaw q L).prod (pairLaw q L)):=by
  let W:=wingLaw q L
  have I:=MeasurePreserving.id (W.prod W)
  have S:MeasurePreserving Prod.swap (W.prod W) (W.prod W):=Measure.measurePreserving_swap
  exact (I.prod S).comp (regroup_law W W W W)

theorem original_early_pair (q:Tilt){L:ℕ}(lp:0<L):
    MeasurePreserving (fun w=>Prod.map (earlyTriple lp) (earlyTriple lp) (orientFour w))
      ((pairLaw q L).prod (pairLaw q L)) ((earlyLaw q lp).prod (earlyLaw q lp)):=by
  have H:MeasurePreserving (earlyTriple lp) (pairLaw q L) (earlyLaw q lp):=⟨measurable_of_countable _,rfl⟩
  exact (H.prod H).comp (oriented_early_law q L)

theorem early_reconstruction {L:ℕ}(lp:0<L)(w:ArrayPair L×ArrayPair L):
    pooledEarly (Prod.map (earlyTriple lp) (earlyTriple lp) (orientFour w))=earlyFive lp w.1 w.2:=rfl

theorem late5_price_measurable (q:Tilt)(n L u v:ℕ):Measurable (fun c:EarlyRecord5=>
    ((tailPairLaw q L u).prod (tailPairLaw q L v)) (late5Event n L c)):=by
  let E:Set (EarlyRecord5×(ArrayPair u×ArrayPair v)):= {z|z.2∈late5Event n L z.1}
  suffices MeasurableSet E from measurable_measure_prodMk_left this
  apply Measurable.setOf
  apply measurable_from_prod_countable_left
  intro z
  apply measurable_from_prod_countable_left
  intro h
  have P₁:Measurable (fun t:ℝ×ℝ=>0≤t.1+(shift z.1.1 z.2.1 ((u:ℤ)-v):ℝ)):=
    (measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_fst.add_const _)))
  have P₂:Measurable (fun t:ℝ×ℝ=>0≤t.2+(shift z.2.2 z.1.2 ((v:ℤ)-u):ℝ)):=
    (measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_snd.add_const _)))
  let U := ((L+u)^2+h.1.1+(tailWeight L z.1.1+tailWeight L z.1.2)=n) ∧
    ((L+v)^2+h.1.2+(tailWeight L z.2.1+tailWeight L z.2.2)=n)
  let V := lateTest L z.1.1 z.2.1 h.2 ((u:ℤ)-v)
  let W := lateTest L z.2.2 z.1.2 (h.2-(h.1.1:ℤ)+h.1.2) ((v:ℤ)-u)
  have C (p:Prop): Measurable (fun _:ℝ×ℝ=>p):=measurable_const
  exact (C U).and ((P₁.and (C V)).and (P₂.and (C W)))

theorem true_two_early_laws (q:Tilt)(n L u v:ℕ)(lp:0<L):
    ((pairLaw q (L+u)).prod (pairLaw q (L+v)))
      {z|(sizeOfArrays (L+u) z.1=n ∧ sizeOfArrays (L+v) z.2=n) ∧
        Dominates (DurfeeCode.mk (L+u) z.1).shape (DurfeeCode.mk (L+v) z.2).shape} =
     ∫⁻c:EarlyWingMark×EarlyWingMark,((tailPairLaw q L u).prod (tailPairLaw q L v))
        (late5Event n L (pooledEarly c)) ∂((earlyLaw q lp).prod (earlyLaw q lp)):=by
  rw [genuine_five_price q n L u v lp]
  have F:Measurable pooledEarly:=by unfold pooledEarly;fun_prop
  exact (original_early_pair q lp).lintegral_comp ((late5_price_measurable q n L u v).comp F)

#print axioms true_two_early_laws
end KiwiLean.R007.BlockFourier.MacroBridge
