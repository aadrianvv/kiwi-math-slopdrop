import KiwiLean.R007.PhysicalLetterLaw
/-! All finite geometric-block fourth moments are finite, before any
normalization or comparison. This removes a moment hypothesis from
the coupling of the two physical vectors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033
open scoped ENNReal

theorem geometric_letter_fourth (p:unitInterval) (h:p≠0) (w:ℝ):
    MemLp (fun n=>w*centeredGeo p n) 4 (geometricMeasure p) := by
  let f:=fun n:ℕ=>(n:ℝ)
  have f4:MemLp f 4 (geometricMeasure p):=by
    apply (integrable_norm_rpow_iff (measurable_of_countable f).aestronglyMeasurable
      (p:=4) (by norm_num) (by norm_num)).mp
    have H:=geom_integrable_pow p h 4
    simpa [f,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] using H
  exact (f4.sub (memLp_const (geoMean p))).const_mul w

theorem geometric_block_fourth (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ) (nz:∀j,p j≠0):
    MemLp (fun x:ℝ=>x) 4 (arraySumLaw (fun i=>letterLaw (p i) (w i)) d) := by
  let G:=fun i:Fin d=>geometricMeasure (p i.val)
  let f:=centeredStatistic (fun i:Fin d=>p i.val) (fun i=>w i.val)
  let A:=Measure.pi G
  have E:=physical_letter_statistic p w d
  rw [←E.map_eq]
  apply (memLp_map_measure_iff measurable_id.aestronglyMeasurable E.measurable.aemeasurable).mpr
  change MemLp (fun z:Fin d→ℕ=>∑i:Fin d,w i.val*centeredGeo (p i.val) (z i)) 4 A
  exact memLp_finsetSum univ (fun i _=>(geometric_letter_fourth _ (nz i.val) _).comp_measurePreserving
    (measurePreserving_eval G i))

#print axioms geometric_block_fourth
end KiwiLean.R007.BlockFourier
