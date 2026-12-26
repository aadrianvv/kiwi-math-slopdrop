import KiwiLean.R033.FourPhysicalPolynomial
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem degreeAssembly_at_site (F:FBM (1/2))(n:ℕ)(z:Fin 3→DyadicWorld F)(j:Fin (n+1)):
    degreeAssembly F n z j.val=wholeEndRead (ordinaryPhysicalStream F) n (2*(n/4)) z j:=by
  by_cases a:j.val<2*(n/4)
  · simp [wholeEndRead,endSite,degreeAssembly,threePiece,a]
  · by_cases b:n-j.val<2*(n/4) <;>simp [wholeEndRead,endSite,degreeAssembly,threePiece,a,b]

#print axioms degreeAssembly_at_site
end KiwiLean.R033
