import KiwiLean.R007.RepeatedPole
import KiwiLean.P4a.ChannelPairing

/-! Whiten the repeated-pole state as (X,2X') with stationary covariance
I. Both coordinates are driven by the *same* one-dimensional noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Matrix KiwiLean.P4a

def slope (u:ℝ):ℝ:=2*velocity u-position u
def pulse (i:Fin 2) : ℝ→ℝ := if i=0 then position else slope
def propagator (t:ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp (-t/2)*(1+t/2), exp (-t/2)*(t/2);
    exp (-t/2)*(-t/2),exp (-t/2)*(1-t/2)]

theorem pulse_cont (i:Fin 2) : Continuous (pulse i) := by
  unfold pulse
  split
  · unfold position velocity; fun_prop
  · unfold slope position velocity; fun_prop

theorem pulse_shift (i:Fin 2) (u t:ℝ) :
    pulse i (u+t)=propagator t i 0*pulse 0 u+propagator t i 1*pulse 1 u := by
  have P:=congrArg Prod.fst (impulse_shift u t)
  have V:=congrArg Prod.snd (impulse_shift u t)
  change position (u+t)=exp (-t/2)*(position u+t*velocity u) at P
  change velocity (u+t)=exp (-t/2)*velocity u at V
  fin_cases i <;> simp [pulse,propagator,slope,P,V] <;> ring

private theorem PP : Pairing position position 1:=Pairing.of_ne one_ne_zero position_energy
private theorem VP : Pairing velocity position (1/2):=
  (Pairing.of_ne (by norm_num) position_velocity).symm
private theorem VV : Pairing velocity velocity (1/2):=Pairing.of_ne (by norm_num) velocity_energy
private theorem SP : Pairing slope position 0:=by
  have h:=VP.diff PP 2 1
  norm_num [slope] at h ⊢
  exact h
private theorem SV : Pairing slope velocity (1/2):=by
  have h:=VV.diff VP.symm 2 1
  norm_num [slope] at h ⊢
  exact h
private theorem SS : Pairing slope slope 1:=by
  have h:=SV.symm.diff SP.symm 2 1
  norm_num [slope] at h ⊢
  exact h

theorem pulse_orthonormal (i j:Fin 2) : Pairing (pulse i) (pulse j) (if i=j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [pulse] <;> first | exact PP | exact SP | exact SP.symm | exact SS

theorem pair_propagator (i j:Fin 2) (t:ℝ) :
    Pairing (fun u=>pulse i (u+t)) (pulse j) (propagator t i j) := by
  have H := (pulse_orthonormal 0 j).lin (pulse_orthonormal 1 j) (propagator t i 0) (propagator t i 1)
  simp_rw [pulse_shift]
  fin_cases j <;> simpa using H

#print axioms pulse_orthonormal
#print axioms pulse_shift
#print axioms pair_propagator
end KiwiLean.R007.Gaussian
