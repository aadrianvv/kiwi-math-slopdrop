import KiwiLean.R007.WhiteCutSupport
import KiwiLean.R007.WhiteSheetProduct
/-! Genuine three-sheet law at two arbitrary real cuts. The common vector
contains the entire central monitoring family AND the two exterior export
coordinates. The private vectors may include all supported Gaussian tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def cutArguments {ι : Type} (a b : ℝ) (t : ι → ℝ) : ι ⊕ Bool → Driving :=
  Sum.elim (fun i => load (t i)) (fun e => if e then endNoise b else pastFlux a)

theorem marked_white_cut_law {Ω ι L R : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a b : ℝ} (ab : a≤b) (t : ι → ℝ) (ht : ∀ i, t i∈Icc a b)
    (u : L → Driving) (v : R → Driving)
    (hu : ∀ i, sheetSupported (Iic a) (u i)) (hv : ∀ i, sheetSupported (Ioi b) (v i)) :
    let M := sheetRead J (cutArguments a b t)
    let X := sheetRead J (fun i => fluxResidual (u i) (pastFlux a))
    let Y := sheetRead J (fun i => fluxResidual (v i) (endNoise b))
    P.map (fun w => (M w,X w,Y w)) = (P.map M).prod ((P.map X).prod (P.map Y)) := by
  let l := fun i => fluxResidual (u i) (pastFlux a)
  let r := fun j => fluxResidual (v j) (endNoise b)
  have pl : sheetSupported (Iic a) (pastFlux a) := restricted_support _ measurableSet_Iic _
  have pr : sheetSupported (Ioi b) (endNoise b) := restricted_support _ measurableSet_Ioi _
  have ls (i : L) : sheetSupported (Iic a) (l i) := supported_residual (hu i) pl
  have rs (j : R) : sheetSupported (Ioi b) (r j) := supported_residual (hv j) pr
  have dis : Disjoint (Iic a) (Ioi b) := Set.disjoint_left.mpr fun _ x y => y.not_ge (x.trans ab)
  have ess := three_sheet_law law (cutArguments a b t) l r
  apply ess
  · intro j i
    rw [real_inner_comm]
    cases j with
    | inl j => exact past_residual_middle (ht j).1 (hu i)
    | inr e =>
      cases e
      · exact residual_flux_zero _ _ (by rw [past_flux_energy];norm_num)
      · exact disjoint_sheet_inner (ls i) pr dis
  · intro j i
    rw [real_inner_comm]
    cases j with
    | inl j => exact future_residual_middle (ht j).2 (hv i)
    | inr e =>
      cases e
      · exact disjoint_sheet_inner (rs i) pl dis.symm
      · exact residual_flux_zero _ _ (by rw [end_energy];norm_num)
  · exact fun i j => disjoint_sheet_inner (ls i) (rs j) dis
#print axioms marked_white_cut_law
end KiwiLean.R007.Gaussian
