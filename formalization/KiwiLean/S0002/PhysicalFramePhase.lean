import KiwiLean.S0002.FourierPhase
import KiwiLean.S0002.FramePlane
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The exact Fourier reduction depends on the underlying unoriented
plane, not the physical orthonormal frame chosen within it. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Complex MeasureTheory CircleLaurent Perturbation
open scoped ComplexConjugate
local instance : Fact (0<T₀) := ⟨by positivity⟩

private theorem angle_of_phase {a b : ℝ} (h : a^2+b^2=1) :
    ∃δ : ℝ,Real.cos δ=a ∧ Real.sin δ=b := by
  let z : ℂ := ⟨a,b⟩
  have hz : ‖z‖^2=1 := by rw [Complex.sq_norm,Complex.normSq_apply];change a*a+b*b=1;nlinarith [h]
  have z1 : ‖z‖=1 := by nlinarith [norm_nonneg z]
  exact ⟨z.arg,by simpa only [z1,one_mul] using Complex.norm_mul_cos_arg z,
    by simpa only [z1,one_mul] using Complex.norm_mul_sin_arg z⟩

private theorem circle_transform (e g : Vec) (δ s : ℝ) (hs : s=1 ∨ s= -1) (t : ℝ) :
    circle (Real.cos δ • e+Real.sin δ • g) ((-s*Real.sin δ) • e+(s*Real.cos δ) • g) t
      =circle e g (s*t+δ) := by
  ext i;rcases hs with rfl|rfl <;> simp [circle,Real.cos_add,Real.sin_add] <;>ring

theorem qStar_phase (e g n : Vec) (a b s : ℝ) (hu : a^2+b^2=1) (hs : s=1 ∨ s= -1) :
    qStar (a•e+b•g) ((-s*b)•e+(s*a)•g) n=qStar e g n := by
  obtain ⟨δ,rfl,rfl⟩ := angle_of_phase hu
  let E' := Real.cos δ • e+Real.sin δ • g
  let G' := (-s*Real.sin δ) • e+(s*Real.cos δ) • g
  have pt (t) : circle E' G' t=circle e g (s*t+δ) := circle_transform e g δ s hs t
  have F (t : ℝ) : onCircle (Fpoly E' G') t=onCircle (Fpoly e g) ((s*t+δ:ℝ):AddCircle T₀) := by
    rw [←eval_F,←eval_F];unfold physicalF;rw [pt]
  have A (t : ℝ) : onCircle (Apoly E' G' n) t=onCircle (Apoly e g n) ((s*t+δ:ℝ):AddCircle T₀) := by
    rw [←eval_A,←eval_A];unfold physicalA;rw [pt]
  have Fr (t : ℝ) : conj (onCircle (Fpoly e g) t)=onCircle (Fpoly e g) t := by rw [←eval_F,Complex.conj_ofReal]
  have Ar (t : ℝ) : conj (onCircle (Apoly e g n) t)=onCircle (Apoly e g n) t := by rw [←eval_A,Complex.conj_ofReal]
  change Jacobi.reduced _ (amp (Fpoly E' G')) (amp (Apoly E' G' n))=_
  unfold qStar Jacobi.reduced
  apply Finset.sum_congr rfl;intro m _
  rw [phase_amplitudes _ _ δ s hs F Fr m,phase_amplitudes _ _ δ s hs A Ar m]

theorem qStar_unoriented_frame (e g n E' G' : Vec)
    (he : StereographicFrame.dot e e=1) (hg : StereographicFrame.dot g g=1)
    (hn : StereographicFrame.dot n n=1) (heg : StereographicFrame.dot e g=0)
    (hen : StereographicFrame.dot e n=0) (hgn : StereographicFrame.dot g n=0)
    (hE : StereographicFrame.dot E' E'=1) (hG : StereographicFrame.dot G' G'=1)
    (hEG : StereographicFrame.dot E' G'=0) (hEn : StereographicFrame.dot E' n=0)
    (hGn : StereographicFrame.dot G' n=0) : qStar E' G' n=qStar e g n := by
  obtain ⟨a,b,s,h,hs,h1,h2⟩ := StereographicFrame.plane_phase e g n E' G' he hg hn heg hen hgn hE hG hEG hEn hGn
  rw [h1,h2];exact qStar_phase e g n a b s h hs

theorem qStar_neg_normal (e g n : Vec) : qStar e g (-n)=qStar e g n := by
  have E : ∀t:ℝ,onCircle (Apoly e g (-n)) t= -onCircle (Apoly e g n) t := by
    intro t;rw [←eval_A,←eval_A];simp [physicalA]
  have H : onCircle (Apoly e g (-n))=(fun x ↦ -onCircle (Apoly e g n) x) :=
    funext fun x ↦ QuotientAddGroup.induction_on x E
  have coeff (m : ℕ) : (Apoly e g (-n)).coeff m= -(Apoly e g n).coeff m := by
    rw [←actual_fourierCoeff,←actual_fourierCoeff,H]
    simpa only [neg_one_mul] using fourierCoeff.const_mul (onCircle (Apoly e g n)) (-1) (m:ℤ)
  unfold qStar Jacobi.reduced
  apply Finset.sum_congr rfl;intro m _
  rw [amp_norm_eq (Apoly e g (-n)),coeff,norm_neg,←amp_norm_eq]

#print axioms qStar_unoriented_frame
#print axioms qStar_neg_normal
end
end KiwiLean.S0002.PhysicalFourier
