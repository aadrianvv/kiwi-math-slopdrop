import KiwiLean.R033.SignedBlockTransform
import KiwiLean.R033.JumpSides
/-! The two genuine cumulative conventions for the entire signed atomic
measure. The right-hand limit at a site adds *all* its atoms, even if an
original coefficient has an atom in its distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped Topology
def signedB (F:FBM (1/2))(wPos wNeg:F.Ω) (b:Bool):ℝ→ℝ:=fun x=>F.B x (if b then wNeg else wPos)
theorem two_sign_cumulative (F:FBM (1/2))(wPos wNeg:F.Ω)(u v g f:ℕ→ℝ)
    {n:ℕ}(np:0<n)(zPos:F.B 0 wPos=0)(zNeg:F.B 0 wNeg=0)
    (pos:∀j,j<n→F.B (2*((j:ℝ)+1)) wPos-F.B (2*(j:ℝ)) wPos=g j+f j)
    (neg:∀j,j<n→F.B (2*((j:ℝ)+1)) wNeg-F.B (2*(j:ℝ)) wNeg=g j-f j)
    (q:ℝ)(b closed:Bool)(y:ℝ)(hy:y∈Icc q (q+2*(n:ℝ))):
    |(∑j:Fin n⊕Fin n,jumpRead closed (signPosition n q j) (signLetter n u v (if b then -1 else 1) j) y)-
      signedB F wPos wNeg b (y-q)|≤runAbs (fun j=>u j-g j) n+runAbs (fun j=>v j-f j) n+
        4*(cellRadius F (2*n) wPos+cellRadius F (2*n) wNeg):=by
  apply both_jump_bounds _ _ (fun z=>signedB F wPos wNeg b (z-q))
    ((F.paths _).comp (continuous_id.sub continuous_const)) _ _ closed y hy
  · intro j
    cases j with
    | inl j=>
      have J:(j.val:ℝ)<n:=by exact_mod_cast j.isLt
      change q+2*(j.val:ℝ)<q+2*(n:ℝ)
      linarith only [J]
    | inr j=>
      have J:(j.val:ℝ)+1≤n:=by exact_mod_cast j.isLt
      change q+2*(j.val:ℝ)+1<q+2*(n:ℝ)
      linarith only [J]
  · intro z hz
    rw [signed_cumulative]
    obtain ⟨k,kn,r,r0,r2,e⟩:=exists_two_cell n np (z-q) (sub_nonneg.mpr hz.1) (by linarith only [hz.2])
    have e':z=q+2*(k:ℝ)+r:=by linarith only [e]
    rw [e,e']
    exact actual_cell_primitive_error F wPos wNeg u v g f kn q r0 r2 zPos zNeg pos neg b
#print axioms both_jump_bounds
#print axioms two_sign_cumulative
end KiwiLean.R033
