import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
/-! Construction from compatible chart laws on a countable cover. Every
additional compact diagnostic patch, not just patches of the chosen atlas,
has the intended restriction; no orientation or partition-of-unity factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set
variable {X:Type*} [MeasurableSpace X]

def gluedAtlasMeasure (U:ℕ→Set X) (m:ℕ→Measure X):Measure X:=
  Measure.sum (fun i=>(m i).restrict (disjointed U i))

theorem glued_atlas_patch (U:ℕ→Set X) (meas:∀i,MeasurableSet (U i))
    (cover:(⋃i,U i)=univ) (m:ℕ→Measure X) (S:Set X) (sm:MeasurableSet S) (mS:Measure X)
    (compatible:∀i,(m i).restrict S=mS.restrict (U i)):
    (gluedAtlasMeasure U m).restrict S=mS:=by
  classical
  have one (i:ℕ):((m i).restrict (disjointed U i)).restrict S =
      mS.restrict (disjointed U i):=by
    rw [Measure.restrict_comm sm,compatible i,Measure.restrict_restrict_of_subset (disjointed_le U i)]
  have whole:(⋃i,disjointed U i)=univ:=(iSup_disjointed U).trans cover
  simp only [gluedAtlasMeasure,Measure.restrict_sum_of_countable,one]
  rw [←mS.restrict_iUnion (disjoint_disjointed U) (fun i=>MeasurableSet.disjointed meas i),
    whole,Measure.restrict_univ]

#print axioms glued_atlas_patch
end KiwiLean.S0003

