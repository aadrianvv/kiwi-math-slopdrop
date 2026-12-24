import KiwiLean.R007.PairCommonCut
import KiwiLean.R007.PairedChargeBridge
/-! Genuine comparison of a larger left square with a smaller right
one. The difference of the two remaining areas is precisely the
difference of terminal signed heights plus the positive area of the
residual corner. Its local area price is independent of every test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def extendPair {d w:ℕ} (x:ArrayPair d) (t:ArrayPair w):ArrayPair (d+w):=
 (Fin.append x.1 t.1,Fin.append x.2 t.2)

private theorem first_app {d w:ℕ} (x:Fin d→ℕ) (t:Fin w→ℕ):
    firstWing (d:=d) (w:=w) (Fin.append x t)=x:=by
  funext i;exact Fin.append_left x t i
private theorem last_app {d w:ℕ} (x:Fin d→ℕ) (t:Fin w→ℕ):
    lastWing (d:=d) (w:=w) (Fin.append x t)=t:=by
  funext i;exact Fin.append_right x t i
private theorem capped_extend {d w k:ℕ} (x:Fin d→ℕ) (t:Fin w→ℕ) (hk:k≤d):
    cappedMass k (Fin.append x t)=cappedMass k x+k*tailCount t := by
  rw [capped_common (d:=d) (w:=w) _ hk,first_app,last_app]
private theorem mass_extend {d w:ℕ} (x:Fin d→ℕ) (t:Fin w→ℕ):
    arrayMass (Fin.append x t)=arrayMass x+tailWeight d t := by
  rw [mass_common (d:=d) (w:=w),first_app,last_app]

theorem tail_charge_split {w:ℕ} (d:ℕ) (t:Fin w→ℕ):
    tailWeight d t=d*tailCount t+arrayMass t := by
  unfold tailWeight tailCount arrayMass
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  ring

def leftGap {d w:ℕ} (z:SignedWings d) (t:ArrayPair w) (k:ℕ):ℤ:=
    cutOfContrast k z.1+((k*(w+tailCount t.1):ℕ):ℤ)
def rightGap {d w:ℕ} (z:SignedWings d) (t:ArrayPair w) (k:ℕ):ℤ:=
    cutOfContrast k z.2-((k*(w+tailCount t.2):ℕ):ℤ)
def driftSafe {d w:ℕ} (z:SignedWings d) (t:ArrayPair w):Prop:=
    (∀k≤d,0≤leftGap z t k) ∧ (∀k≤d,0≤rightGap z t k)

theorem true_drifted_tests {d w:ℕ} (v:ArrayPair d×ArrayPair d) (t:ArrayPair w)
    (h:sizeOfArrays (d+w) (extendPair v.1 t)=sizeOfArrays d v.2):
    Dominates (DurfeeCode.mk (d+w) (extendPair v.1 t)).shape (DurfeeCode.mk d v.2).shape ↔
      driftSafe (splitFour v).1 t := by
  rw [pair_common_capped _ _ h,min_eq_right (by omega : d≤d+w)]
  unfold driftSafe leftGap rightGap splitFour orientFour extendPair
  simp only [contrast_cut]
  have row (k A B T:ℕ):k*d+B≤k*(d+w)+(A+k*T) ↔ 0≤(A:ℤ)-B+((k*(w+T):ℕ):ℤ):=by
    simp only [Nat.mul_add]
    omega
  have col (k A B T:ℕ):k*(d+w)+(A+k*T)≤k*d+B ↔ 0≤(B:ℤ)-A-((k*(w+T):ℕ):ℤ):=by
    simp only [Nat.mul_add]
    omega
  constructor <;> rintro ⟨R,C⟩ <;> constructor <;> intro k hk
  · have H:=R k hk;rw [capped_extend _ _ hk] at H;exact (row _ _ _ _).mp H
  · have H:=C k hk;rw [capped_extend _ _ hk] at H;exact (col _ _ _ _).mp H
  · rw [capped_extend _ _ hk];exact (row _ _ _ _).mpr (R k hk)
  · rw [capped_extend _ _ hk];exact (col _ _ _ _).mpr (C k hk)

private theorem terminal_capped {d:ℕ} (x:Fin d→ℕ):cappedMass d x=arrayMass x:=by
  unfold cappedMass arrayMass
  apply sum_congr rfl;intro i _
  rw [min_eq_right i.isLt]

/-- At the final cut the algebraic endpoint mismatch is geometrically
the size of the genuine residual partition in the southeast corner. -/
theorem endpoint_area_difference {d w:ℕ} (v:ArrayPair d×ArrayPair d) (t:ArrayPair w):
    (sizeOfArrays (d+w) (extendPair v.1 t):ℤ)-(sizeOfArrays d v.2:ℤ)=
      leftGap (splitFour v).1 t d-rightGap (splitFour v).1 t d+sizeOfArrays w t := by
  unfold leftGap rightGap splitFour orientFour extendPair sizeOfArrays
  simp only [mass_extend,tail_charge_split,contrast_cut,terminal_capped]
  push_cast
  ring

theorem sizes_terminal_bridge {d w:ℕ} (v:ArrayPair d×ArrayPair d) (t:ArrayPair w) (n:ℕ):
    (sizeOfArrays (d+w) (extendPair v.1 t)=n ∧ sizeOfArrays d v.2=n) ↔
    (rightGap (splitFour v).1 t d-leftGap (splitFour v).1 t d=(sizeOfArrays w t:ℤ)) ∧
    rightBase (splitFour v).1+commonCharge (splitFour v).2=n := by
  have E:=endpoint_area_difference v t
  have R:=(common_area_identities v).2
  omega

open Classical in
theorem fixed_tail_price (q:Tilt) (d n:ℕ) {w:ℕ} (t:ArrayPair w):
    ((pairLaw q d).prod (pairLaw q d))
      {v| (sizeOfArrays (d+w) (extendPair v.1 t)=n ∧ sizeOfArrays d v.2=n) ∧
         Dominates (DurfeeCode.mk (d+w) (extendPair v.1 t)).shape (DurfeeCode.mk d v.2).shape} =
      ∫⁻z, (if driftSafe z t ∧ rightGap z t d-leftGap z t d=(sizeOfArrays w t:ℤ) then
         pairLaw (squaredTilt q) d {l|rightBase z+commonCharge l=n} else 0)
         ∂((contrastLaw q d).prod (contrastLaw q d)) := by
  let B:Set (SignedWings d × ArrayPair d):={s|(driftSafe s.1 t ∧ rightGap s.1 t d-leftGap s.1 t d=(sizeOfArrays w t:ℤ))
    ∧ rightBase s.1+commonCharge s.2=n}
  have HB:MeasurableSet B:=(Set.to_countable B).measurableSet
  have E:{v:ArrayPair d×ArrayPair d|(sizeOfArrays (d+w) (extendPair v.1 t)=n ∧ sizeOfArrays d v.2=n) ∧
      Dominates (DurfeeCode.mk (d+w) (extendPair v.1 t)).shape (DurfeeCode.mk d v.2).shape} = splitFour ⁻¹' B := by
    ext v;change ((_ ∧ _) ∧ _) ↔ (_ ∧ _) ∧ _
    constructor
    · rintro ⟨A,H⟩;obtain ⟨T,P⟩:=(sizes_terminal_bridge v t n).mp A
      exact ⟨⟨(true_drifted_tests v t (A.1.trans A.2.symm)).mp H,T⟩,P⟩
    · rintro ⟨⟨H,T⟩,P⟩;have A:=(sizes_terminal_bridge v t n).mpr ⟨T,P⟩
      exact ⟨A,(true_drifted_tests v t (A.1.trans A.2.symm)).mpr H⟩
  rw [E,(four_independent_fields q d).measure_preimage HB.nullMeasurableSet,Measure.prod_apply HB]
  apply lintegral_congr;intro z
  by_cases P:driftSafe z t ∧ rightGap z t d-leftGap z t d=(sizeOfArrays w t:ℤ)
  · rw [ite_eq_left P];congr 1;ext l;change ((_ ∧ _) ∧ _)↔_;simp [P]
  · rw [ite_eq_right P]
    have F:Prod.mk z ⁻¹' B=∅:=by ext l;change ((_ ∧ _) ∧ _)↔False;simp [P]
    rw [F,measure_empty]

#print axioms endpoint_area_difference
#print axioms fixed_tail_price
end KiwiLean.R007.BlockFourier
