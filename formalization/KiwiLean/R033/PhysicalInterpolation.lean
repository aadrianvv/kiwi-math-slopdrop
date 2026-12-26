import KiwiLean.R033.BrownianCellEnvelope
import KiwiLean.R033.ParityPrefix
/-! Genuine continuum error controls for the joint +/− sign channels.
The random normal letters in the half-cell interpolation are themselves
estimated by increments of the two physical Brownian paths, not by an
additional independent set of samples. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

def cellRadius (F:FBM (1/2)) (n:ℕ)(w:F.Ω):ℝ:=sqrt (cellEnvelopeSq n (F.block n w))

theorem cellRadius_nonnegative (F:FBM (1/2))(n:ℕ)(w:F.Ω):0≤cellRadius F n w:=sqrt_nonneg _

theorem physical_one_cell (F:FBM (1/2)){n j:ℕ}(jn:j<n)(w:F.Ω){r:ℝ}(r0:0≤r)(r1:r≤1):
    |F.B ((j:ℝ)+r) w-F.B (j:ℝ) w|≤cellRadius F n w:=by
  let t:I:=⟨r,r0,r1⟩
  have H:=cell_envelope_pointwise (⟨j,jn⟩:Fin n) t (F.block n w)
  have step:(j:ℝ)+1≤n:=by exact_mod_cast jn
  have np:0<(n:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt jn)
  change |F.block n w (rescale (n:ℝ) ((j:ℝ)+r))-F.block n w (rescale n (j:ℝ))|^2≤_ at H
  rw [F.block_rescale np (add_nonneg (Nat.cast_nonneg _) r0) (by linarith only [step,r1]),
    F.block_rescale np (Nat.cast_nonneg _) (by linarith only [step])] at H
  exact Real.le_sqrt_of_sq_le H

theorem physical_two_cell (F:FBM (1/2)){n k:ℕ}(kn:k<n)(w:F.Ω){r:ℝ}(r0:0≤r)(r2:r≤2):
    |F.B (2*(k:ℝ)+r) w-F.B (2*(k:ℝ)) w|≤2*cellRadius F (2*n) w:=by
  have kn0:2*k<2*n:=by omega
  have kn1:2*k+1<2*n:=by omega
  have R:=cellRadius_nonnegative F (2*n) w
  by_cases r1:r≤1
  · have H:=physical_one_cell F kn0 w r0 r1
    push_cast at H
    linarith only [H,R]
  · have A:=physical_one_cell F kn0 w (r:=1) zero_le_one le_rfl
    have B:=physical_one_cell F kn1 w (r:=r-1) (by linarith) (by linarith)
    push_cast at A B
    rw [show 2*(k:ℝ)+1+(r-1)=2*(k:ℝ)+r by ring] at B
    exact (abs_sub_le (F.B (2*(k:ℝ)+r) w) (F.B (2*(k:ℝ)+1) w) (F.B (2*(k:ℝ)) w)).trans
      (by linarith only [A,B])

theorem normal_letters_from_two_paths {u v dp dm:ℝ}(ep:u+v=dp)(em:u-v=dm):
    |u|+|v|≤|dp|+|dm|:=by
  subst dp;subst dm
  rcases le_total 0 u with hu|hu <;>rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg (add_nonneg hu hv)]
    linarith only [abs_nonneg (u-v)]
  · rw [abs_of_nonneg hu,abs_of_nonpos hv,abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
    linarith only [abs_nonneg (u+v)]
  · rw [abs_of_nonpos hu,abs_of_nonneg hv,abs_of_nonpos (sub_nonpos.mpr (hu.trans hv))]
    linarith only [abs_nonneg (u+v)]
  · rw [abs_of_nonpos hu,abs_of_nonpos hv,abs_of_nonpos (add_nonpos hu hv)]
    linarith only [abs_nonneg (u-v)]

/-- Both signs use the same coefficient realization and the genuine independent
Brownian marginals. The bound is uniform across every real location in a cell. -/
theorem actual_cell_primitive_error (F:FBM (1/2))(wPos wNeg:F.Ω)
    (u v g f:ℕ→ℝ) {n k:ℕ}(kn:k<n)(q:ℝ){r:ℝ}(r0:0≤r)(r2:r≤2)
    (zPos:F.B 0 wPos=0)(zNeg:F.B 0 wNeg=0)
    (pos:∀j,j<n→F.B (2*((j:ℝ)+1)) wPos-F.B (2*(j:ℝ)) wPos=g j+f j)
    (neg:∀j,j<n→F.B (2*((j:ℝ)+1)) wNeg-F.B (2*(j:ℝ)) wNeg=g j-f j)
    (b:Bool):
    let s:ℝ:=if b then -1 else 1
    let w:=if b then wNeg else wPos
    |(paritySteps n q 0 u (q+2*(k:ℝ)+r)+s*paritySteps n q 1 v (q+2*(k:ℝ)+r))-F.B (2*(k:ℝ)+r) w|
      ≤runAbs (fun j=>u j-g j) n+runAbs (fun j=>v j-f j) n+
        4*(cellRadius F (2*n) wPos+cellRadius F (2*n) wNeg):=by
  have A:=physical_two_cell F kn wPos (r:=2) (by norm_num) le_rfl
  have B:=physical_two_cell F kn wNeg (r:=2) (by norm_num) le_rfl
  rw [show 2*(k:ℝ)+2=2*((k:ℝ)+1) by ring,pos k kn] at A
  rw [show 2*(k:ℝ)+2=2*((k:ℝ)+1) by ring,neg k kn] at B
  have L:=normal_letters_from_two_paths (u:=g k) (v:=f k) rfl rfl
  have Ap:=cellRadius_nonnegative F (2*n) wPos
  have Bp:=cellRadius_nonnegative F (2*n) wNeg
  cases b with
  | false=>
    have h:=paired_cell_primitive_gap u v g f (fun t=>F.B t wPos) kn 1 (by norm_num) q r0 r2 zPos
      (fun j h=>by simpa only [one_mul] using pos j h)
    have C:=physical_two_cell F kn wPos r0 r2
    simpa only [Bool.false_eq_true,ite_false] using (h.trans (by linarith only [A,B,L,C,Bp] :
        _ ≤ runAbs (fun j=>u j-g j) n+runAbs (fun j=>v j-f j) n+4*(cellRadius F (2*n) wPos+cellRadius F (2*n) wNeg)))
  | true=>
    have h:=paired_cell_primitive_gap u v g f (fun t=>F.B t wNeg) kn (-1) (by norm_num) q r0 r2 zNeg
      (fun j h=>by simpa only [neg_one_mul,sub_eq_add_neg] using neg j h)
    have C:=physical_two_cell F kn wNeg r0 r2
    simpa only [ite_true] using (h.trans (by linarith only [A,B,L,C,Ap] :
        _ ≤ runAbs (fun j=>u j-g j) n+runAbs (fun j=>v j-f j) n+4*(cellRadius F (2*n) wPos+cellRadius F (2*n) wNeg)))
#print axioms actual_cell_primitive_error
end KiwiLean.R033
