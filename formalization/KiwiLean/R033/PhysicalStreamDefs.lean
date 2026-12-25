import KiwiLean.R033.DyadSequenceLaw
import KiwiLean.R033.InterleavedIID
import KiwiLean.R033.SignBlockPriceDefs
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
abbrev DyadicWorld (F:FBM (1/2)):=∀i:ℕ,SignBlock F (2^i)

def dyadRawProjection (F:FBM (1/2))(i:ℕ)(v:DyadicWorld F):Fin ((2^i)*2)→ℝ:=
  interleavePair _ ((v i).2.1.1,(v i).2.2.1)

def ordinaryPhysicalStream (F:FBM (1/2))(z:DyadicWorld F):ℕ→ℝ:=flattenDyads (fun i=>dyadRawProjection F i z)
theorem raw_dyad_site (F:FBM (1/2))(z:DyadicWorld F)(i:ℕ)(v:Fin ((2^i)*2)):
     ordinaryPhysicalStream F z (firstDyadSite i+v.val)=dyadRawProjection F i z v:=by
  exact flattenDyads_site _ i v

#print axioms raw_dyad_site
end KiwiLean.R033
