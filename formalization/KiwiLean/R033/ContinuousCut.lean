import KiwiLean.R033.ContinuousNoise
import KiwiLean.R033.TruncatedCorrelation
/-! Global-in-time path continuity of the true physically cut off reference
noise, by contracting squared pulse differences before invoking the Gaussian
continuity theorem. No deterioration with either endpoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal

private theorem expand_gram (ν:Measure ℝ) (Ii:∀s t,Integrable (fun y=>pulse s y*pulse t y) ν) (s t:ℝ) :
    ∫y,(pulse s y-pulse t y)^2 ∂ν =
      (∫y,pulse s y*pulse s y ∂ν)-2*(∫y,pulse s y*pulse t y ∂ν)+(∫y,pulse t y*pulse t y ∂ν) := by
  have E (y:ℝ):(pulse s y-pulse t y)^2 = (pulse s y*pulse s y-2*(pulse s y*pulse t y))+pulse t y*pulse t y:=by ring
  have H:=integral_add ((Ii s s).sub ((Ii s t).const_mul 2)) (Ii t t)
  simp only [Pi.sub_apply] at H
  simp_rw [E];rw [H,integral_sub (Ii s s) ((Ii s t).const_mul 2),integral_const_mul]

theorem window_increment {a b:ℝ} (ha:0≤a) (ab:a≤b) (s t:ℝ):
    windowKernel a b s s-2*windowKernel a b s t+windowKernel a b t t≤|s-t|:=by
  let w:=volume.restrict (Ioc a b)
  let v:=volume.restrict (Ioi (0:ℝ))
  have small:Ioc a b⊆Ioi 0:=fun _ h=>lt_of_le_of_lt ha h.1
  have Iv (s t:ℝ):Integrable (fun y=>pulse s y*pulse t y) v:=pulses_integrable s t 0
  have Iw (s t:ℝ):Integrable (fun y=>pulse s y*pulse t y) w:=(pulses_integrable s t 0).mono_set small
  have S (s t:ℝ):(∫y,pulse s y*pulse t y ∂w)=windowKernel a b s t:=
    (intervalIntegral.integral_of_le ab).symm.trans (window_gram s t a b)
  have V (s t:ℝ):(∫y,pulse s y*pulse t y ∂v)=stationary s t:=full_pulse_gram s t
  have M (t:ℝ):MemLp (pulse t) 2 v:=by
    apply (memLp_two_iff_integrable_sq (by unfold pulse;fun_prop)).2
    simpa only [sq] using Iv t t
  have I:IntegrableOn (fun y=>(pulse s y-pulse t y)^2) (Ioi 0):=((M s).sub (M t)).integrable_sq
  have bound:=setIntegral_mono_set I (ae_of_all _ fun _=>sq_nonneg _) (Eventually.of_forall small)
  have l:=expand_gram w Iw s t;rw [S,S,S] at l
  have r:=expand_gram v Iv s t;rw [V,V,V] at r
  calc _ = _ := l.symm
    _ ≤ _ := bound
    _ = _ := r
    _ ≤ _ := by
      have zero (u:ℝ):stationary u u=1:=by simp [stationary]
      rw [zero,zero];linarith [sech_increment s t]

theorem continuous_window_reference {a b:ℝ} (ha:0≤a) (ab:a≤b):
    ContinuousReference (windowKernel a b) :=
  continuous_of_increment _ (window_reference a b ab) (window_increment ha ab)
#print axioms window_increment
#print axioms continuous_window_reference
end KiwiLean.R033
