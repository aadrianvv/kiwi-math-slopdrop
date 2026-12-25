import KiwiLean.R404.Dec24SkorokhodDistance
/-! Evaluating either end of a finite closed time interval is 1-Lipschitz in
the actual printed Skorokhod distance, at every path, jumps permitted. We do
not identify it with a fixed interior slice of a different window. -/
noncomputable section
namespace KiwiLean.R404.GPSClockDistance
open Set Order
open scoped ENNReal
def leftEnd (K:ℝ)(hp:0≤K):Window K:=⟨-K, le_rfl,neg_le_self hp⟩
theorem fixes_leftEnd {K:ℝ}(hp:0≤K)(e:Change K):e (leftEnd K hp)=leftEnd K hp:=by
 apply le_antisymm
 · have h:leftEnd K hp≤e.symm (leftEnd K hp):=(e.symm (leftEnd K hp)).property.1
   simpa only [OrderIso.apply_symm_apply] using e.monotone h
 · exact (e (leftEnd K hp)).property.1
theorem left_endpoint_le_interval {Z:Type*} [PseudoMetricSpace Z] {K:ℝ}(hp:0≤K)(x y:ℝ→Z):
   ENNReal.ofReal (dist (x (-K)) (y (-K))) ≤ interval K x y:=by
 apply le_iInf
 intro e
 apply le_trans _ (le_max_right _ _)
 have p: ENNReal.ofReal (dist (x (leftEnd K hp).val) (y (e (leftEnd K hp)).val)) ≤ spatialCost e x y :=
   le_iSup_of_le (leftEnd K hp) le_rfl
 rwa [fixes_leftEnd] at p
#print axioms left_endpoint_le_interval
end KiwiLean.R404.GPSClockDistance
