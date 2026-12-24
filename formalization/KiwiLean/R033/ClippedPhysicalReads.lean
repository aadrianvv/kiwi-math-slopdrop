import KiwiLean.R033.JumpSides
/-! Read any clipped finite atomic measure in either ordering, including
an atom exactly at the cutoff. The backward pass uses the *closed*
forward cumulative, not the strict one. No forced atom at an integration
endpoint and no assumption on spacing or signs are required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
variable {ι:Type*} [Fintype ι]

theorem clipped_forward_pulse (F:FBM (1/2))(w:F.Ω) (x u:ι→ℝ) {a r M:ℝ}
    (ar:a<r)(left:∀i,a≤x i)
    (bound:∀y∈Icc a r,|(∑i,atomStep (x i) (u i) y)-F.B (y-a) w|≤M)(t:ℝ):
    |(∑i,if x i<r then pulse t (x i)*u i else 0)-brownianPulse F ar.le t w|≤pulse t a*M:=by
  classical
  let X:=fun i=>if x i<r then x i else a
  let U:=fun i=>if x i<r then u i else 0
  have L(i):a≤X i:=by dsimp only [X];split_ifs <;> first | exact le_rfl | exact left i
  have R(i):X i<r:=by dsimp only [X];split_ifs <;>assumption
  have eq(i)(y:ℝ)(hy:y≤r):atomStep (X i) (U i) y=atomStep (x i) (u i) y:=by
    by_cases h:x i<r
    · simp [X,U,h]
    · have h':¬x i<y:=fun g=>h (g.trans_le hy)
      simp [X,U,h,atomStep,h']
  have T(i):pulse t (X i)*U i=(if x i<r then pulse t (x i)*u i else 0):=by by_cases h:x i<r <;>simp [X,U,h]
  rw [←show (∑i,pulse t (X i)*U i)=(∑i,if x i<r then pulse t (x i)*u i else 0) from Finset.sum_congr rfl fun i _=>T i]
  apply discrete_brownian_pulse_gap F ar X U L R w _ t
  intro y hy
  simpa only [eq _ y hy.2] using bound y hy

theorem clipped_reverse_pulse (x u:ι→ℝ) {a r M:ℝ}
    (ar:a<r)(left:∀i,a≤x i)(hp:0≤M)
    (bound:∀b:Bool,∀y∈Icc a r,|(∑i,jumpRead b (x i) (u i) y)|≤M)(J t:ℝ):
    |∑i,if x i<r then pulse t (J-x i)*u i else 0| ≤ pulse t (J-r)*(2*M):=by
  classical
  let X:=fun i=>if x i<r then J-x i else J-r
  let U:=fun i=>if x i<r then u i else 0
  let a':=J-r
  let b':=J-a+1
  have ab:a'≤b':=by dsimp only [a',b'];linarith only [ar]
  have L(i):a'≤X i:=by
    dsimp only [X,a']
    split_ifs with h
    · exact sub_le_sub_left h.le _
    · exact le_rfl
  have R(i):X i<b':=by dsimp only [X,b'];split_ifs with h <;>linarith only [left i,ar]
  have T(i):pulse t (X i)*U i=(if x i<r then pulse t (J-x i)*u i else 0):=by by_cases h:x i<r <;>simp [X,U,h]
  have balance(i)(z:ℝ)(ylt:J-z<r):atomStep (X i) (U i) z=atomStep (x i) (u i) r-jumpRead true (x i) (u i) (J-z):=by
    by_cases h:x i<r
    · by_cases g:x i≤J-z
      · have f:¬J-x i<z:=by linarith only [g]
        simp [X,U,h,atomStep,jumpRead,g,f]
      · have f:J-x i<z:=by linarith only [lt_of_not_ge g]
        simp [X,U,h,atomStep,jumpRead,g,f]
    · have g:¬x i≤J-z:=fun v=>h (v.trans_lt ylt)
      simp [X,U,h,atomStep,jumpRead,g]
  have zeroBelow(i)(z:ℝ)(lo:z≤J-r):atomStep (X i) (U i) z=0:=by
    simp only [atomStep,ite_eq_right (not_lt_of_ge (lo.trans (L i)))]
  have total:|(∑i,atomStep (x i) (u i) r)|≤M:=bound false r ⟨ar.le,le_rfl⟩
  have P:∀z∈Icc a' b',|(∑i,atomStep (X i) (U i) z)|≤2*M:=by
    intro z _
    by_cases lo:z≤J-r
    · simp only [zeroBelow _ z lo,Finset.sum_const_zero,abs_zero];linarith
    · have ylt:J-z<r:=by linarith only [lt_of_not_ge lo]
      simp_rw [balance _ z ylt]
      rw [Finset.sum_sub_distrib]
      by_cases ya:a≤J-z
      · have D:=bound true (J-z) ⟨ya,ylt.le⟩
        exact (abs_sub ..).trans (by linarith only [total,D])
      · have Z(i):jumpRead true (x i) (u i) (J-z)=0:=by
          have g:¬x i≤J-z:=fun v=>ya ((left i).trans v)
          simp [jumpRead,g]
        simp only [Z,Finset.sum_const_zero,sub_zero]
        linarith only [total,hp]
  have I:IntervalIntegrable (fun y=>pulse t y*(∑i,atomStep (X i) (U i) y)) volume a' b':=by
    simp only [Finset.mul_sum]
    have eq:(fun y=>∑i,pulse t y*atomStep (X i) (U i) y)=(∑i,fun y=>pulse t y*atomStep (X i) (U i) y):=by funext y;simp
    rw [eq]
    exact IntervalIntegrable.sum Finset.univ (fun i _=>pulse_step_integrable _ _ _ _ _)
  have bd:=primitiveOutput_le_integrable ab t (fun y=>∑i,atomStep (X i) (U i) y) I P
  rw [discrete_block_primitive X U L R] at bd
  simpa only [T,a'] using bd
#print axioms clipped_forward_pulse
#print axioms clipped_reverse_pulse
end KiwiLean.R033
