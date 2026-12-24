import KiwiLean.S0002.PerturbationPolynomial
import KiwiLean.S0002.CircleLaurent

/-! Concrete mode functions of a physical great circle and its normal.  No
numerical coefficient is assumed to represent either physical function. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Complex LaurentPolynomial CircleLaurent Perturbation MeasureTheory

abbrev Vec := V ℝ
def circle (e g : Vec) (θ : ℝ) : Vec := fun i ↦ e i*Real.cos θ+g i*Real.sin θ

def physicalF (e g : Vec) (θ : ℝ) : ℝ := perturbation (circle e g θ)
def physicalA (e g n : Vec) (θ : ℝ) : ℝ := fderiv ℝ perturbation (circle e g θ) n

def X (e g : Vec) : V Λ := fun i ↦ circleCoordinate (e i) (g i)
def Fpoly (e g : Vec) : Λ := fIn (C (1/2)) (C (1/1000)) (X e g)
def Apoly (e g n : Vec) : Λ := aIn (C (1/2)) (C (1/1000)) (X e g) (fun i ↦ C (n i:ℂ))

private theorem real_comp (x : Vec) : Complex.ofRealHom ∘ x = fun i ↦ (x i:ℂ) := by
  funext i; rfl

private theorem ec (x : Vec) : ((perturbation x:ℝ):ℂ)=
    fIn (1/2:ℂ) (1/1000) (fun i ↦ (x i:ℂ)) := by
  simpa [perturbation,real_comp] using map_fIn Complex.ofRealHom (1/2:ℝ) (1/1000) x

private theorem ea (x n : Vec) : ((fderiv ℝ perturbation x n:ℝ):ℂ)=
    aIn (1/2:ℂ) (1/1000) (fun i ↦ (x i:ℂ)) (fun i ↦ (n i:ℂ)) := by
  rw [actual_normal]
  simpa [real_comp] using map_aIn Complex.ofRealHom (1/2:ℝ) (1/1000) x n

theorem eval_F (e g : Vec) (θ : ℝ) : (physicalF e g θ:ℂ)=onCircle (Fpoly e g) θ := by
  unfold physicalF Fpoly
  rw [ec,onCircle,map_fIn,eval₂_C,eval₂_C]; congr 1
  funext i; exact (eval_coordinate _ _ _).symm

theorem eval_A (e g n : Vec) (θ : ℝ) : (physicalA e g n θ:ℂ)=onCircle (Apoly e g n) θ := by
  unfold physicalA Apoly
  rw [ea,onCircle,map_aIn,eval₂_C,eval₂_C]; congr 1
  · funext i; exact (eval_coordinate _ _ _).symm
  · funext i; exact (eval_const _ _).symm

theorem amplitude_F (e g : Vec) (m : ℕ) : amp (Fpoly e g) m =
    (Spectral.cosine (physicalF e g) m/π,Spectral.sine (physicalF e g) m/π) := by
  apply physical_amp _ _ (eval_F e g)
  exact ((smooth_perturbation 1).continuous.comp (continuous_pi fun i ↦ by unfold circle; fun_prop)).intervalIntegrable ..

theorem amplitude_A (e g n : Vec) (m : ℕ) : amp (Apoly e g n) m =
    (Spectral.cosine (physicalA e g n) m/π,Spectral.sine (physicalA e g n) m/π) := by
  apply physical_amp _ _ (eval_A e g n)
  have P := (smooth_perturbation 1).continuous_fderiv (by simp)
  exact ((P.comp (continuous_pi fun i ↦ by unfold circle; fun_prop)).clm_apply continuous_const).intervalIntegrable ..

#print axioms eval_F
#print axioms eval_A
#print axioms amplitude_F
#print axioms amplitude_A
end
end KiwiLean.S0002.PhysicalFourier
