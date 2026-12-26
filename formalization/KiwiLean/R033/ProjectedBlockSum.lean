import KiwiLean.R033.CutPhysicalError
import KiwiLean.R033.PhysicalStreamDefs
/-! Sum the actual signed approximation errors over all cropped prefix cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def refPiece (F:FBM (1/2))(z:DyadicWorld F)(i:ℕ)(R:ℝ)(sg:Bool)(t:ℝ):ℝ:=
  let q:=actualStart i
  let r:=min R (q+2*((2^i:ℕ):ℝ))
  if h:q<r then brownianPulse F h.le t (if sg then (z i).1.2 else (z i).1.1) else 0

def ownCharge (F:FBM (1/2))(z:DyadicWorld F)(i:ℕ)(R t:ℝ):ℝ:=
  sqrt 2*physicalErrorMark F (2^i) R (z i)*blockProfile (log (actualStart i)) t
def oppositeCharge (F:FBM (1/2))(z:DyadicWorld F)(i:ℕ)(R t:ℝ):ℝ:=
  2*sqrt 2*physicalErrorMark F (2^i) R (z i)*blockProfile (log R) t

theorem finite_sum_perturbation {ι:Type*}(V:Finset ι)(f w d:ι→ℝ)
    (b:∀i∈V,|f i-w i|≤d i):
    |(∑i∈V,f i)-(∑i∈V,w i)|≤∑i∈V,d i:=by
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum b)

theorem projected_block_sums (F:FBM (1/2)){H:ℕ}(L:DyadicWorld F)
    (good:∀i,fullPrimitiveMatch F (2^i) (L i))(sg:Bool){J:ℝ}(rev:2*((H:ℝ)+2)≤J)(t:ℝ):
    let R:ℝ:=(H:ℝ)+2
    let N:=prefixCover H
    let v:=fun b i=>physicalAtomRead F (2^i) (L i) sg b (actualStart i) R J t
    |(∑i∈range N,v false i)-(∑i∈range N,refPiece F L i R sg t)|≤∑i∈range N,ownCharge F L i R t
    ∧ |∑i∈range N,v true i|≤∑i∈range N,oppositeCharge F L i R t:=by
  dsimp only
  constructor
  · apply finite_sum_perturbation
    intro i hi
    have ic:=Finset.mem_range.mp hi
    have h:actualStart i<min ((H:ℝ)+2) (actualStart i+2*((2^i:ℕ):ℝ)):=lt_min (actualStart_cover_lt (H:=H) ic)
      (lt_add_of_pos_right _ (by positivity))
    have B:=(own_opposite_original_block F (H:=H) ic (L i) (good i) sg rev t).1
    simpa only [refPiece,ownCharge,h,dite_true] using B
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i hi
    exact (own_opposite_original_block F (H:=H) (Finset.mem_range.mp hi) (L i) (good i) sg rev t).2
#print axioms projected_block_sums
end KiwiLean.R033
