import KiwiLean.R007.ExactNormalizedAllComparison
import KiwiLean.R007.ExactPairLateBridgePrice
/-! Five sufficient early observations for the two true size pins AND
every row and reversed-column comparison. The apparently sixth scalar
is redundant: row contrast minus reversed-column contrast equals the
difference of the two early charges. This is an exact finite identity,
not a post-conditioning independence statement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal
abbrev EarlyRecord5:=(ℝ×ℝ)×(ℕ×ℕ)×ℤ

def earlyFive {L:ℕ}(lp:0<L)(x y:ArrayPair L):EarlyRecord5:=
  ((cutTolerance lp (contrastRow (x.1,y.1)),cutTolerance lp (contrastRow (y.2,x.2))),
    (arrayMass x.1+arrayMass x.2,arrayMass y.1+arrayMass y.2),earlyEnd x.1 y.1)

def colContrast (c:EarlyRecord5):ℤ:=c.2.2-(c.2.1.1:ℤ)+c.2.1.2

theorem colContrast_exact {L:ℕ}(lp:0<L)(x y:ArrayPair L):colContrast (earlyFive lp x y)=earlyEnd y.2 x.2:=by
  unfold earlyFive colContrast earlyEnd;simp only[Nat.cast_add];ring

def late5Event {u v:ℕ}(n L:ℕ)(c:EarlyRecord5):Set (ArrayPair u×ArrayPair v):={z|
   (((L+u)^2+c.2.1.1+(tailWeight L z.1.1+tailWeight L z.1.2)=n) ∧
     ((L+v)^2+c.2.1.2+(tailWeight L z.2.1+tailWeight L z.2.2)=n)) ∧
    ((0≤c.1.1+(shift z.1.1 z.2.1 ((u:ℤ)-v):ℝ) ∧ lateTest L z.1.1 z.2.1 c.2.2 ((u:ℤ)-v)) ∧
    (0≤c.1.2+(shift z.2.2 z.1.2 ((v:ℤ)-u):ℝ) ∧ lateTest L z.2.2 z.1.2 (colContrast c) ((v:ℤ)-u)))}

theorem actual_five_marks {u v L:ℕ}(n:ℕ)(lp:0<L)(x y:ArrayPair L):
    late5Event (u:=u) (v:=v) n L (earlyFive lp x y) =
      (lateFiber (w:=u) n x×ˢlateFiber (w:=v) n y)∩{z|rawAccept x y z.1 z.2}:=by
  ext z
  change ((_ ∧ _) ∧ ((_ ∧ _) ∧ (_ ∧ _))) ↔ ((z.1∈lateFiber n x ∧ z.2∈lateFiber n y) ∧ rawAccept x y z.1 z.2)
  rw [late_charge,late_charge,rawAccept,packed_low_tolerance lp,packed_low_tolerance lp,colContrast_exact]
  rfl

theorem same_record_same_full_event {u v L:ℕ}(n:ℕ)(lp:0<L)(x y x' y':ArrayPair L)(same:earlyFive lp x y=earlyFive lp x' y'):
    (lateFiber (w:=u) n x×ˢlateFiber (w:=v) n y)∩{z|rawAccept x y z.1 z.2} =
    (lateFiber (w:=u) n x'×ˢlateFiber (w:=v) n y')∩{z|rawAccept x' y' z.1 z.2}:=by
  rw [←actual_five_marks n lp x y,same,actual_five_marks]

theorem genuine_five_price (q:Tilt)(n L u v:ℕ)(lp:0<L):
    ((pairLaw q (L+u)).prod (pairLaw q (L+v)))
      {z|(sizeOfArrays (L+u) z.1=n ∧ sizeOfArrays (L+v) z.2=n) ∧
        Dominates (DurfeeCode.mk (L+u) z.1).shape (DurfeeCode.mk (L+v) z.2).shape} =
     ∫⁻w:ArrayPair L×ArrayPair L,((tailPairLaw q L u).prod (tailPairLaw q L v))
       (late5Event n L (earlyFive lp w.1 w.2)) ∂((pairLaw q L).prod (pairLaw q L)):=by
  rw [exact_pinned_pair];apply lintegral_congr;intro w;rw [actual_five_marks]
  exact (two_atom_price _ _ _ _ _ (Set.to_countable _).measurableSet).symm

#print axioms genuine_five_price
end KiwiLean.R007.BlockFourier.MacroBridge

