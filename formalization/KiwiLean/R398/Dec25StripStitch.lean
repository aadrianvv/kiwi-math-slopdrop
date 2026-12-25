import KiwiLean.R398.Dec25StripOrient
/-! Exact proof split from R398/StripRSWUnconditional; no new RSW assumption. -/
namespace KiwiLean.R398.Arm.RingRSW
open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

theorem grown_stitched_lower {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    p0^(2*j+1) ≤ (siteLaw critical).real (horizontalRect 0 0 (16*k+j*k) (15*k)) := by
  let μ := siteLaw critical
  induction j with
  | zero => simpa using grown_translated_lower hk 0 0
  | succ j ih =>
    let w := 16*k+j*k
    let n := 15*k
    let x := ((w-n:ℕ):ℤ)
    let E := horizontalRect 0 0 w n
    let F := horizontalRect x 0 (16*k) n
    let G := verticalRect x 0 n n
    have EF : p0 ≤ μ.real F := grown_translated_lower hk x 0
    have EG : p0 ≤ μ.real G := grown_vertical_lower hk x 0
    have fE := axisRectangle_finite 0 0 w n
    have fF := axisRectangle_finite x 0 (16*k) n
    have fG := axisRectangle_finite x 0 n n
    have lE := local_horizontalRect 0 0 w n
    have lF := local_horizontalRect x 0 (16*k) n
    have lG := local_verticalRect x 0 n n
    have uE := upper_horizontalRect 0 0 w n
    have uF := upper_horizontalRect x 0 (16*k) n
    have uG := upper_verticalRect x 0 n n
    have L : p0^2 ≤ μ.real (F ∩ G) := by
      rw [pow_two]
      exact (mul_le_mul EF EG p0_pos.le measureReal_nonneg).trans
        (critical_harris fF fG uF uG lF lG)
    have hw : n ≤ w := by dsimp [n,w]; omega
    have hv : n ≤ 16*k := by dsimp [n]; omega
    have sub : E ∩ (F ∩ G) ⊆ horizontalRect 0 0 (w+(16*k-n)) n := by
      intro ω h
      exact horizontalRect_glue (by dsimp [n]; omega) hw hv h.1
        (by simpa only [zero_add] using h.2.1) (by simpa only [zero_add] using h.2.2)
    have hW : w+(16*k-n) = 16*k+(j+1)*k := by
      dsimp [w,n]; rw [Nat.add_mul,one_mul]; omega
    rw [← hW,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact ((mul_le_mul ih L (pow_nonneg p0_pos.le _) measureReal_nonneg).trans
      (critical_harris fE (fF.union fG) uE (uF.inter uG) lE (lF.inter lG))).trans
        (measureReal_mono sub)


end
end KiwiLean.R398.Arm.RingRSW
