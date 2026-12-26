import KiwiLean.R007.UnequalPairedPaths
/-! Remove the fixed-tail presentation: the original, unequal-side,
two-partition Boltzmann probability is the iterated signed-bridge
price against the two independent physical tail laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def tailWingLaw (q:Tilt) (d w:ℕ):Measure (Fin w→ℕ):=Measure.pi fun j=>geometricMeasure (geomSuccess q (d+j.val))
instance (q:Tilt) (d w:ℕ):IsProbabilityMeasure (tailWingLaw q d w):=by unfold tailWingLaw;infer_instance
def tailPairLaw (q:Tilt) (d w:ℕ):Measure (ArrayPair w):=(tailWingLaw q d w).prod (tailWingLaw q d w)
instance (q:Tilt) (d w:ℕ):IsProbabilityMeasure (tailPairLaw q d w):=by unfold tailPairLaw;infer_instance

theorem append_wing_law (q:Tilt) (d w:ℕ):
    MeasurePreserving (Fin.appendEquiv (α:=ℕ) d w)
      ((wingLaw q d).prod (tailWingLaw q d w)) (wingLaw q (d+w)) := by
  let e:=Fin.appendEquiv (α:=ℕ) d w
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton (fun z=>?_)⟩
  have E:e ⁻¹' {z}={e.symm z}:=by ext v;exact e.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),E]
  change ((wingLaw q d).prod (tailWingLaw q d w)) {(firstWing z,lastWing z)}=_
  rw [←Set.singleton_prod_singleton,Measure.prod_prod]
  unfold wingLaw tailWingLaw
  simp only [Measure.pi_singleton]
  rw [Fin.prod_univ_add]
  rfl

theorem append_wing_pair_law (q:Tilt) (d w:ℕ):
    MeasurePreserving (fun z:ArrayPair d × ArrayPair w=>extendPair z.1 z.2)
       ((pairLaw q d).prod (tailPairLaw q d w)) (pairLaw q (d+w)) := by
  let A:=wingLaw q d
  let B:=tailWingLaw q d w
  have J:=regroup_law A A B B
  exact ((append_wing_law q d w).prod (append_wing_law q d w)).comp J

def makePair {d w:ℕ} (u:ArrayPair w × (ArrayPair d × ArrayPair d)):ArrayPair (d+w) × ArrayPair d:=
  (extendPair u.2.1 u.1,u.2.2)
theorem two_physical_pairs (q:Tilt) (d w:ℕ):
    MeasurePreserving (@makePair d w) ((tailPairLaw q d w).prod ((pairLaw q d).prod (pairLaw q d)))
      ((pairLaw q (d+w)).prod (pairLaw q d)) := by
  let T:=tailPairLaw q d w
  let A:=pairLaw q d
  have H:=measurePreserving_prodAssoc T A A
  have S:MeasurePreserving Prod.swap (T.prod A) (A.prod T):=Measure.measurePreserving_swap
  exact (((append_wing_pair_law q d w).comp S).prod (MeasurePreserving.id A)).comp H.symm

open Classical in
theorem actual_unequal_paired_price (q:Tilt) (d w n:ℕ):
    ((pairLaw q (d+w)).prod (pairLaw q d))
      {v|(sizeOfArrays (d+w) v.1=n ∧ sizeOfArrays d v.2=n) ∧
        Dominates (DurfeeCode.mk (d+w) v.1).shape (DurfeeCode.mk d v.2).shape} =
      ∫⁻t, ∫⁻z, (if driftSafe z t ∧ rightGap z t d-leftGap z t d=(sizeOfArrays w t:ℤ) then
         pairLaw (squaredTilt q) d {l|rightBase z+commonCharge l=n} else 0)
         ∂((contrastLaw q d).prod (contrastLaw q d)) ∂tailPairLaw q d w := by
  let B:Set (ArrayPair (d+w) × ArrayPair d):={v|(sizeOfArrays (d+w) v.1=n ∧ sizeOfArrays d v.2=n) ∧
    Dominates (DurfeeCode.mk (d+w) v.1).shape (DurfeeCode.mk d v.2).shape}
  change ((pairLaw q (d+w)).prod (pairLaw q d)) B=_
  rw [←(two_physical_pairs q d w).measure_preimage (Set.to_countable B).measurableSet.nullMeasurableSet,
       Measure.prod_apply ((Set.to_countable _).measurableSet)]
  exact lintegral_congr fun t=>fixed_tail_price q d n t

#print axioms two_physical_pairs
#print axioms actual_unequal_paired_price
end KiwiLean.R007.BlockFourier
