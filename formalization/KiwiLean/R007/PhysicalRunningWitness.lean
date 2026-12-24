import KiwiLean.R007.PhysicalBoundaryProcess
import KiwiLean.R007.PhysicalCellPrefix
/-! An all-prefix, all-even-moment coupling cost for the actual
unpermuted sequence of geometric letters against its Gaussian cells.
The price does not sum a boundary error once per cell: that would
lose the polynomial gain. Instead each completed prefix is charged
once per row and each inside error once per cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem physical_path_meas {m l:ℕ} (h:ℕ→ℝ) (hp:∀j,0<h j) (i:ℕ):
    Measurable (fun z:Fin m→CellRow l=>physicalCellError h hp z i):=by
  by_cases e:i<m*l
  · have x:Measurable (fun z:Fin m→CellRow l=>(z (⟨i,e⟩:Fin (m*l)).divNat).1.2 (⟨i,e⟩:Fin (m*l)).modNat):=
      (measurable_pi_apply _).comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _)))
    have g:Measurable (fun z:Fin m→CellRow l=>(z (⟨i,e⟩:Fin (m*l)).divNat).2 (⟨i,e⟩:Fin (m*l)).modNat):=
      (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))
    simpa only [physicalCellError,dite_eq_left e,originalPath,normalPath,Pi.sub_def,Function.comp_def] using
      ((measurable_of_countable (fun n:ℕ=>h i*centeredGeo (expSuccess (h i) (hp i)) n)).comp x).sub g
  · simp only [physicalCellError,dite_eq_right e];exact measurable_const

theorem extremal_prefix_split {m l:ℕ}(hm:0<m)(hl:0<l)
    (h:ℕ→ℝ)(hp:∀j,0<h j)(z:Fin m→CellRow l):
   ∃g:Fin m,∃t:Fin (l+1),runAbs (physicalCellError h hp z) (m*l)=
     |(∑j:Fin g.val,rowResidual h hp j.val (z (j.castLE g.isLt.le)))+coupledPrefix h hp g t.val (by omega) (z g)|:=by
  obtain ⟨n,hn,e⟩:=runAbs_witness (physicalCellError h hp z) (m*l)
  obtain ⟨g,t,eq⟩:=prefix_position hm hl n hn
  exact ⟨g,t,e.trans (congrArg abs (eq ▸ physical_prefix_split h hp z g t.val (by omega)))⟩
#print axioms extremal_prefix_split
end KiwiLean.R007.BlockFourier
