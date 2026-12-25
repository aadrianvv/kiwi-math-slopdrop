import KiwiLean.R007.DurfeeWeightedMixture
import KiwiLean.R007.GlobalDeficit
import KiwiLean.R007.ExactTemperaturePrices

/-! Exact disintegration of the genuine integer-size, all-cuts event
over arbitrary collections of Durfee sides, including restriction to
or deletion of macroscopic tails. No limit or size approximation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

def jointAtom {M:ℝ}(p:0<M)(d j:ℕ):ℝ:=
  (pairLaw (boltzTilt M p) d).real {v|v∈event d ∧ sizeOfArrays d v=j}

def markedSizeOn (j:ℕ)(J:Set ℕ):Set DurfeeCode:=
  Switch.allCuts j (fun _=>0) ∩ {u|u.d∈J}

theorem exact_passing_code {d:ℕ}(v:ArrayPair d):v∈event d ↔ gapTests (fun _=>0) ⟨d,v⟩:=by
  rw [accepted_iff]
  simp only [gapTests,rdgap,sub_nonneg,Nat.cast_le,add_zero]

theorem real_discrete_side_mixture (q:Tilt)(E:Set DurfeeCode):
    (boltzLaw q).real E=∑'d:ℕ,(sideLaw q).real {d}*(pairLaw q d).real (DurfeeCode.mk d ⁻¹' E):=by
  have Z(d:ℕ):atSide q d E=(pairLaw q d) (DurfeeCode.mk d ⁻¹' E):=by
    rw [atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have H (d:ℕ):ENNReal.ofReal (sideWeight q d)*(atSide q d E)≠∞:=by
    rw [Z];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  change (boltzLaw q E).toReal=_
  rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight,Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (normalizer_pos _).le]
  rw [ENNReal.tsum_toReal_eq H,←tsum_mul_left]
  apply tsum_congr;intro d
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sideWeight_pos _ _).le,Z,sideLaw_atom]
  change _=_*(((pairLaw q d) _).toReal)
  ring

theorem marked_side_size_mixture {M:ℝ}(p:0<M)(j:ℕ)(J:Set ℕ):
    (boltzLaw (boltzTilt M p)).real (markedSizeOn j J)=
      ∑'d:ℕ,(sideLaw (boltzTilt M p)).real {d} * J.indicator (fun d=>jointAtom p d j) d:=by
  rw [real_discrete_side_mixture]
  apply tsum_congr;intro d
  congr 1
  by_cases yes:d∈J
  · rw [indicator_of_mem yes,jointAtom]
    congr 1; ext v
    change ((sizeOfArrays d v=j ∧ gapTests (fun _=>0) ⟨d,v⟩) ∧ d∈J) ↔ v∈event d ∧ sizeOfArrays d v=j
    rw [exact_passing_code];tauto
  · rw [indicator_of_notMem yes,show (DurfeeCode.mk d ⁻¹' markedSizeOn j J)=∅ from by
          apply Set.eq_empty_iff_forall_notMem.mpr;intro v hv;exact yes hv.2,measureReal_empty]

theorem marked_all_split (q:Tilt)(j:ℕ)(J:Set ℕ):
    (boltzLaw q).real (Switch.allCuts j (fun _=>0)) =
    (boltzLaw q).real (markedSizeOn j J)+(boltzLaw q).real (markedSizeOn j Jᶜ):=by
  have U:Switch.allCuts j (fun _=>0)=markedSizeOn j J ∪ markedSizeOn j Jᶜ:=by ext v;simp [markedSizeOn];tauto
  have D:Disjoint (markedSizeOn j J) (markedSizeOn j Jᶜ):=by
    apply Set.disjoint_left.mpr;intro v a b;exact b.2 a.2
  rw [U,measureReal_union D MeasurableSet.of_discrete]

theorem marked_side_tail_bound (q:Tilt)(j:ℕ)(J:Set ℕ):
    (boltzLaw q).real (markedSizeOn j J)≤(sideLaw q).real J:=by
  change _≤((boltzLaw q).map DurfeeCode.d).real J
  rw[measureReal_def (μ:=(boltzLaw q).map DurfeeCode.d),
     Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  exact measureReal_mono (fun _ h=>h.2)

#print axioms marked_side_size_mixture
#print axioms marked_all_split
end KiwiLean.R007.BlockFourier.Temperature
