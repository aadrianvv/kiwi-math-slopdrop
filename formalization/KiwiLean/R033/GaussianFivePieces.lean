import KiwiLean.R033.GaussianFourBulk
import KiwiLean.R033.GaussianSignMass
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem gaussian_five_pieces (h:NormalCoeffs a μ) (L:PathLaw stationary) (m:ℕ)
    {r c:ℝ} (hr:0<r) (hc:0≤c) (mass:c≤lowMass μ a (2*m+1) (edgeSet r)) :
    c*survival L.samples L.μ (log ((2+r)/r))^4 ≤ μ.real {ω|∀x,(kac (2*m+1) (fun j=>a j ω)).eval x≤0} := by
  let T:=chartStop r
  let p:=survival L.samples L.μ T
  have hp:0≤p:=measureReal_nonneg
  let F:=lowMass μ a (2*m+1)
  let A:=innerSet T 1; let B:=innerSet T (-1); let C:=outerSet T 1;let D:=outerSet T (-1)
  have sc:=chart_marginals h L m (chartStop_nonneg hr) (show (1:ℝ)^2=1 by norm_num)
  have tc:=chart_marginals h L m (chartStop_nonneg hr) (show (-1:ℝ)^2=1 by norm_num)
  have boundA:p≤F A:=sc.1
  have boundB:p≤F B:=tc.1
  have boundC:p≤F C:=sc.2
  have boundD:p≤F D:=tc.2
  have od:Odd (2*m+1):=⟨m,by omega⟩
  have bind (s t:Set ℝ):F s*F t≤F (s∪t):=lowMass_union h od s t
  have a2:p^2≤F (A∪B):=by
    rw [sq];exact (mul_le_mul boundA boundB hp measureReal_nonneg).trans (bind A B)
  have b2:p^2≤F (C∪D):=by
    rw [sq];exact (mul_le_mul boundC boundD hp measureReal_nonneg).trans (bind C D)
  have p4:p^4≤F ((A∪B)∪(C∪D)):=by
    rw [show p^4=p^2*p^2 by ring]
    exact (mul_le_mul a2 b2 (sq_nonneg _) measureReal_nonneg).trans (bind _ _)
  have finish:c*p^4≤F (((A∪B)∪(C∪D))∪edgeSet r):=by
    rw [mul_comm];exact (mul_le_mul p4 mass hc measureReal_nonneg).trans (bind _ _)
  have cover:((A∪B)∪(C∪D))∪edgeSet r=univ:=by
    simpa only [A,B,C,D,T,Set.union_assoc] using chart_cover hr
  rw [cover] at finish
  rw [←lowMass_univ]
  simpa only [p,T,chartStop_log hr] using finish

#print axioms gaussian_five_pieces
end KiwiLean.R033
