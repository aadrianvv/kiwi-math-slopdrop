import KiwiLean.R007.ExactPairEarlyLate
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Genuine finite paired cut event at two separately imposed areas.
Given the early arrays, the original high Gibbs *shapes* are independent.
Condition each high shape on its own area before applying the joint
non-product path test; do not make a conditional independence claim
about the two resulting comparison inequalities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

theorem unpin {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (S:Set α):
    μ S • ProbabilityTheory.cond μ S=μ.restrict S:=by
  by_cases z:μ S=0
  · rw [z,zero_smul,Measure.restrict_eq_zero.mpr z]
  · rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel z (measure_ne_top μ S),one_smul]

theorem two_atom_price {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S:Set α) (T:Set β) (E:Set (α×β)) (hE:MeasurableSet E) :
    (μ.prod ν) ((S ×ˢ T) ∩ E)=μ S*ν T*((ProbabilityTheory.cond μ S).prod (ProbabilityTheory.cond ν T)) E:=by
  calc
    _=((μ.restrict S).prod (ν.restrict T)) E:=by rw [Measure.prod_restrict,Measure.restrict_apply hE,inter_comm]
    _=(((μ S) • ProbabilityTheory.cond μ S).prod ((ν T) • ProbabilityTheory.cond ν T)) E:=by rw [unpin,unpin]
    _=_:=by rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply];simp only [smul_eq_mul,mul_assoc]

def lateFiber {L w:ℕ} (n:ℕ) (x:ArrayPair L):Set (ArrayPair w):=
  {A | sizeOfArrays (L+w) (extendPair x A)=n}

theorem late_charge {L w:ℕ} (n:ℕ) (x:ArrayPair L) (A:ArrayPair w):
    A∈lateFiber n x ↔ (L+w)^2 + (arrayMass x.1+arrayMass x.2)
          + (tailWeight L A.1+tailWeight L A.2) = n:=by
  have E (v:Fin L→ℕ)(t:Fin w→ℕ):arrayMass (Fin.append v t)=arrayMass v+tailWeight L t:=by
    unfold arrayMass tailWeight
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  change sizeOfArrays (L+w) (extendPair x A)=n ↔ _
  unfold sizeOfArrays extendPair
  simp only [E]
  constructor <;> intro H <;> linarith only[H]

def unpacked {L u v:ℕ}(w:(ArrayPair L×ArrayPair L) × (ArrayPair u×ArrayPair v)):
    ArrayPair (L+u)×ArrayPair (L+v):=(extendPair w.1.1 w.2.1,extendPair w.1.2 w.2.2)

theorem split_both_laws (q:Tilt)(L u v:ℕ):
    MeasurePreserving (@unpacked L u v)
      (((pairLaw q L).prod (pairLaw q L)).prod ((tailPairLaw q L u).prod (tailPairLaw q L v)))
      ((pairLaw q (L+u)).prod (pairLaw q (L+v))):=by
  exact ((append_wing_pair_law q L u).prod (append_wing_pair_law q L v)).comp
      (regroup_law (pairLaw q L) (pairLaw q L) (tailPairLaw q L u) (tailPairLaw q L v))

/-- Original fixed-side two-area ordered comparison, as two true scalar
lattice prices multiplied by the paid conditional joint event. Also valid
if either demanded lattice fiber is empty. -/
theorem exact_pinned_pair (q:Tilt)(n L u v:ℕ):
    ((pairLaw q (L+u)).prod (pairLaw q (L+v)))
      {z|(sizeOfArrays (L+u) z.1=n ∧ sizeOfArrays (L+v) z.2=n) ∧
        Dominates (DurfeeCode.mk (L+u) z.1).shape (DurfeeCode.mk (L+v) z.2).shape} =
    ∫⁻w:ArrayPair L×ArrayPair L,
      tailPairLaw q L u (lateFiber n w.1) * tailPairLaw q L v (lateFiber n w.2) *
        ((ProbabilityTheory.cond (tailPairLaw q L u) (lateFiber n w.1)).prod
         (ProbabilityTheory.cond (tailPairLaw q L v) (lateFiber n w.2))) {ab|rawAccept w.1 w.2 ab.1 ab.2}
      ∂((pairLaw q L).prod (pairLaw q L)):=by
  let D:Set (ArrayPair (L+u)×ArrayPair (L+v)):={z|(sizeOfArrays (L+u) z.1=n ∧ sizeOfArrays (L+v) z.2=n) ∧
        Dominates (DurfeeCode.mk (L+u) z.1).shape (DurfeeCode.mk (L+v) z.2).shape}
  change ((pairLaw q (L+u)).prod (pairLaw q (L+v))) D=_
  rw [←(split_both_laws q L u v).measure_preimage (Set.to_countable D).measurableSet.nullMeasurableSet,
       Measure.prod_apply ((Set.to_countable _).measurableSet)]
  apply lintegral_congr
  intro w
  let E:Set (ArrayPair u×ArrayPair v):={ab|rawAccept w.1 w.2 ab.1 ab.2}
  have C:(Prod.mk w) ⁻¹' (unpacked ⁻¹' D)=(lateFiber n w.1×ˢlateFiber n w.2)∩E:=by
    ext ab
    change ((_ ∧ _) ∧ _) ↔ (_ ∧ _) ∧ _
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨a,b⟩,(exact_paired_tests _ _ _ _ (a.trans b.symm)).mp h⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨a,b⟩,(exact_paired_tests _ _ _ _ (a.trans b.symm)).mpr h⟩
  rw [C]
  exact two_atom_price _ _ _ _ _ (Set.to_countable E).measurableSet

#print axioms exact_pinned_pair
end KiwiLean.R007.BlockFourier.MacroBridge

