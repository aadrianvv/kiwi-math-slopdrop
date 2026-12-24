import KiwiLean.R007.LocalNoiseTent
import KiwiLean.R007.CuspTentPartition
/-! Exact normalization of the *actual* three-position white-noise cells:
none of the interpolation weights here is an approximate white load. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

theorem normalized_cell_eq {h:ℝ} (hh:0<h) (z:ℝ):
    cellWeight h z/cellWeight h 0=hatRatio h (max (h-|z|) 0) := by
  let v:=max (h-|z|) 0/2
  have E:exp v-exp (-v)=2*sinh v:=by rw [sinh_eq];ring
  have F:exp (h/2)-exp (-(h/2))=2*sinh (h/2):=by rw [sinh_eq];ring
  have hs:0<sinh (h/2):=sinh_pos_iff.mpr (by linarith)
  have hc:0<sqrt 2:=sqrt_pos.mpr (by norm_num)
  simp only [cellWeight,abs_zero,sub_zero,max_eq_left hh.le,hatRatio,neg_div]
  change ((exp v-exp (-v))/sqrt 2)/((exp (h/2)-exp (-(h/2)))/sqrt 2)=sinh v/sinh (h/2)
  rw [E,F]
  field_simp [hc.ne',hs.ne']

theorem adjacent_cell_interpolates {h r a b f ω M:ℝ} (hh:0<h) (hr:0≤r) (rh:r≤h)
    (hω:0≤ω) (ha:|a-f|≤ω) (hb:|b-f|≤ω) (hM:|f|≤M):
    |cellWeight h r/cellWeight h 0*a+cellWeight h (r-h)/cellWeight h 0*b-f|
      ≤ω+(1-1/cosh (h/4))*M := by
  rw [normalized_cell_eq hh,normalized_cell_eq hh,abs_of_nonneg hr,abs_of_nonpos (sub_nonpos.mpr rh),
    max_eq_left (sub_nonneg.mpr rh),show h- -(r-h)=r by ring,max_eq_left hr]
  exact hat_interpolation_error hh hr rh hω ha hb hM

/-- This second difference kills both homogeneous solutions, even if the
two coefficients came from the same raw noise and depend on the horizon. -/
theorem exterior_cell_invisible (h t a b:ℝ):
  (exp (h/2)+exp (-h/2))*(a*exp (-t/2)+b*exp (t/2))-
    (a*exp (-(t-h)/2)+b*exp ((t-h)/2))-(a*exp (-(t+h)/2)+b*exp ((t+h)/2))=0 := by
  rw [show -(t-h)/2=(-t/2)+(h/2) by ring, show (t-h)/2=(t/2)+(-h/2) by ring,
    show -(t+h)/2=(-t/2)+(-h/2) by ring,show (t+h)/2=(t/2)+(h/2) by ring]
  simp only [exp_add]
  ring
#print axioms normalized_cell_eq
#print axioms adjacent_cell_interpolates
#print axioms exterior_cell_invisible
end KiwiLean.R007.Gaussian
