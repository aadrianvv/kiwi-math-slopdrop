
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! A partially matched coupling can be completed without changing either
marginal or throwing away a joint event that has already been paid for.
This is the measure-theoretic part of the finite continuity-partition
argument; it makes no reference to a Skorokhod theorem. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCouple
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem equal_remainders (a : Measure X) (b : Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (equal : a univ = b univ) : ∃ t : Measure (X × Y), t.fst = a ∧ t.snd = b := by
  by_cases zero : a univ = 0
  · have az := Measure.measure_univ_eq_zero.mp zero
    have bz := Measure.measure_univ_eq_zero.mp (equal.symm.trans zero)
    exact ⟨0,by simp [az],by simp [bz]⟩
  let c := (a univ)⁻¹
  have inv : c * a univ = 1 := ENNReal.inv_mul_cancel zero (measure_ne_top a _)
  use c • a.prod b
  constructor
  · rw [Measure.fst,Measure.map_smul c measurable_fst.aemeasurable,Measure.map_fst_prod,←equal,smul_smul,inv,one_smul]
  · rw [Measure.snd,Measure.map_smul c measurable_snd.aemeasurable,Measure.map_snd_prod,smul_smul,inv,one_smul]

theorem complete_subcoupling (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (s : Measure (X × Y)) [IsFiniteMeasure s] (left : s.fst ≤ a) (right : s.snd ≤ b) :
    ∃ t : Measure (X × Y), t.fst = a ∧ t.snd = b ∧ s ≤ t ∧ IsProbabilityMeasure t := by
  obtain ⟨q,hq,kq⟩ := equal_remainders (a-s.fst) (b-s.snd) (by
    simp only [Measure.sub_apply MeasurableSet.univ left,Measure.sub_apply MeasurableSet.univ right,
      measure_univ,Measure.fst_univ,Measure.snd_univ])
  have l : (q+s).fst = a := by rw [Measure.fst_add,hq,Measure.sub_add_cancel_of_le left]
  have r : (q+s).snd = b := by rw [Measure.snd_add,kq,Measure.sub_add_cancel_of_le right]
  exact ⟨q+s,l,r,Measure.le_add_left le_rfl,⟨by rw [← Measure.fst_univ,l,measure_univ]⟩⟩

#print axioms complete_subcoupling
end KiwiLean.R404.OrdinaryCouple
end

