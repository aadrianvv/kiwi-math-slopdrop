import KiwiLean.R033.AllCellBudgets
import KiwiLean.R033.AllDyadicPaths
import KiwiLean.R033.SignsFromMaximalPaths
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem all_physical_dyadic_primitives (F:FBM (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∀i:ℕ,∃Q:Measure (SignBlock F (2^i)), IsProbabilityMeasure Q ∧
       MeasurePreserving Prod.fst Q (F.μ.prod F.μ) ∧
       MeasurePreserving (fun z:SignBlock F (2^i)=>interleavePair _ (z.2.1.1,z.2.2.1)) Q (Measure.pi (fun _:Fin ((2^i)*2)=>ν)) ∧
       Integrable (fun z=>physicalMark F (2^i) z^2) Q ∧
       (∫z,physicalMark F (2^i) z^2 ∂Q)≤C/((i:ℝ)+1)^γ ∧
       ∀ᵐ z ∂Q,fullPrimitiveMatch F (2^i) z :=
  signed_blocks_of_maximal_paths F ν H (all_cell_budgets γ) (all_dyadic_original_paths ν H H0 H2 hg mom)
#print axioms all_physical_dyadic_primitives
end KiwiLean.R033
