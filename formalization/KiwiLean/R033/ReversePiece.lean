import KiwiLean.R033.ThreePieceRead
/-! Swapping the two physical streams is exactly, coefficient by
coefficient, the reciprocal finite polynomial; no independent copy of the
other ordering is introduced. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem threePiece_flip {n H j:ℕ}(cut:2*H≤n)(hj:j≤n)(L R M:ℕ→ℝ):
    threePiece n H L R M (n-j)=threePiece n H R L (fun k=>M (n-k)) j:=by
  simp only [threePiece,show n-(n-j)=j by omega]
  by_cases a:j<H
  · have b:¬n-j<H:=by omega
    simp only [a,b,ite_false,ite_true]
  · by_cases b:n-j<H <;>simp only [a,b,ite_false,ite_true]

theorem shifted_stream_reciprocal {n H:ℕ}(cut:2*H≤n)(L R M:ℕ→ℝ)(s t:ℝ):
    shiftedKacRead (n+1) (fun j=>threePiece n H L R M (n-j)) s t=
      shiftedKacRead (n+1) (threePiece n H R L (fun j=>M (n-j))) s t:=by
  apply Finset.sum_congr rfl
  intro j hj
  have h:j≤n:=by have z:=Finset.mem_range.mp hj;omega
  change pulse t ((j:ℝ)+2)*(threePiece n H L R M (n-j)*s^j)=_
  rw [threePiece_flip cut h L R M]

#print axioms shifted_stream_reciprocal
end KiwiLean.R033
