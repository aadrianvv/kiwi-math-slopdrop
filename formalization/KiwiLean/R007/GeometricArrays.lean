import KiwiLean.R007.Histogram
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Constructions.Pi
/-! Genuine finite products of independent geometric counts, including
their exact atom on every configuration of the two Durfee wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
abbrev Tilt := Set.Ioo (0:ℝ) 1
def geomSuccess (q:Tilt) (k:ℕ):unitInterval :=
  ⟨1-(q:ℝ)^(k+1),sub_nonneg.mpr (pow_lt_one₀ q.property.1.le q.property.2 (Nat.succ_ne_zero k)).le,
   sub_le_self _ (pow_nonneg q.property.1.le _)⟩
theorem geomSuccess_ne_zero (q:Tilt) (k:ℕ) : geomSuccess q k ≠ 0 := by
  intro e
  have E := congrArg Subtype.val e
  change 1-(q:ℝ)^(k+1)=0 at E
  exact (sub_pos.mpr (pow_lt_one₀ q.property.1.le q.property.2 (Nat.succ_ne_zero k))).ne' E
def wingLaw (q:Tilt) (d:ℕ) : Measure (Fin d → ℕ) :=
  Measure.pi (fun i:Fin d=>geometricMeasure (geomSuccess q i.val))
instance (q:Tilt) (d:ℕ) : IsProbabilityMeasure (wingLaw q d) := by
  unfold wingLaw
  infer_instance
def pairLaw (q:Tilt) (d:ℕ) : Measure ((Fin d→ℕ)×(Fin d→ℕ)) :=
  (wingLaw q d).prod (wingLaw q d)
instance (q:Tilt) (d:ℕ) : IsProbabilityMeasure (pairLaw q d) := by
  unfold pairLaw
  infer_instance
def sideFactor (q:Tilt) (d:ℕ):ℝ := ∏i:Fin d,(1-(q:ℝ)^(i.val+1))
theorem sideFactor_pos (q:Tilt)(d:ℕ):0<sideFactor q d := by
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr (pow_lt_one₀ q.property.1.le q.property.2 (Nat.succ_ne_zero i.val))
theorem scalarAtom (q:Tilt)(k j:ℕ):
    (geometricMeasure (geomSuccess q k)).real {j} =
      (1-(q:ℝ)^(k+1))*(q:ℝ)^((k+1)*j) := by
  rw [geometricMeasure_real_singleton (geomSuccess_ne_zero q k)]
  change (1-(1-(q:ℝ)^(k+1)))^j * _ = _
  rw [sub_sub_cancel,←pow_mul,mul_comm]
  rfl
theorem wingLaw_atom (q:Tilt)(d:ℕ)(v:Fin d→ℕ):
    (wingLaw q d).real {v}=sideFactor q d*(q:ℝ)^(arrayMass v) := by
  rw [measureReal_def,wingLaw,Measure.pi_singleton,ENNReal.toReal_prod]
  change (∏ i:Fin d,(geometricMeasure (geomSuccess q i.val)).real {v i})=_
  simp only [scalarAtom,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl
theorem pairLaw_atom (q:Tilt)(d:ℕ)(v:(Fin d→ℕ)×(Fin d→ℕ)):
    (pairLaw q d).real {v}=(sideFactor q d)^2*(q:ℝ)^(arrayMass v.1+arrayMass v.2) := by
  obtain ⟨x,y⟩:=v
  rw [measureReal_def,pairLaw,←Set.singleton_prod_singleton,Measure.prod_prod,ENNReal.toReal_mul]
  change (wingLaw q d).real {x}*(wingLaw q d).real {y}=_
  rw [wingLaw_atom,wingLaw_atom,pow_add]
  ring
#print axioms scalarAtom
#print axioms wingLaw_atom
#print axioms pairLaw_atom
end KiwiLean.R007