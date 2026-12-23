import KiwiLean.S0002.PhysicalVariation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Haar-invariance establishes that the square of each **actual** physical
Fourier amplitude is insensitive to the choice of basepoint and orientation
of the circle. No claim about the arithmetic table is used. -/
namespace KiwiLean.S0002.CircleLaurent
noncomputable section
open Real Complex MeasureTheory LaurentPolynomial
open scoped ComplexConjugate
local instance : Fact (0<T₀) := ⟨by positivity⟩
private abbrev S := AddCircle T₀

private theorem char_add (m : ℤ) (x y : S) :
    fourier m (x+y)=fourier m x * fourier m y := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

private theorem char_neg (m : ℤ) (x : S) : fourier m (-x)=fourier (-m) x := by
  simp only [fourier_apply,smul_neg,neg_smul]

private theorem char_norm (m : ℤ) (x : S) : ‖fourier m x‖=1 := Circle.norm_coe _

private theorem phase_norm (f : S→ℂ) (δ : S) (m : ℤ) :
    ‖fourierCoeff (fun x ↦ f (x+δ)) m‖=‖fourierCoeff f m‖ := by
  have H : fourierCoeff f m =fourier (-m) δ*fourierCoeff (fun x ↦ f (x+δ)) m := by
    change (∫ x, fourier (-m) x*f x ∂AddCircle.haarAddCircle)=
      fourier (-m) δ*∫ x, fourier (-m) x*f (x+δ) ∂AddCircle.haarAddCircle
    rw [←integral_add_right_eq_self (fun x ↦ fourier (-m) x*f x) δ,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [char_add];ring
  have H' := congrArg norm H
  simpa only [norm_mul,char_norm,one_mul] using H'.symm

private theorem reflected (f : S→ℂ) (m : ℤ) :
    fourierCoeff (fun x ↦ f (-x)) m=fourierCoeff f (-m) := by
  change (∫ x, fourier (-m) x*f (-x) ∂AddCircle.haarAddCircle)=
    ∫ x, fourier (- -m) x*f x ∂AddCircle.haarAddCircle
  rw [←integral_neg_eq_self (fun x ↦ fourier (-m) x*f (-x)) AddCircle.haarAddCircle]
  simp only [neg_neg,char_neg]

private theorem real_symmetry (f : S→ℂ) (hreal : ∀x,conj (f x)=f x) (m : ℤ) :
    ‖fourierCoeff f (-m)‖=‖fourierCoeff f m‖ := by
  have H : fourierCoeff f (-m)=conj (fourierCoeff f m) := by
    simp only [fourierCoeff,neg_neg,smul_eq_mul,←integral_conj]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [map_mul,hreal,←fourier_neg,neg_neg]
  rw [H,RCLike.norm_conj]

theorem amp_norm_eq (p : Λ) (m : ℕ) :
    Jacobi.normSq (amp p m)=4*‖p.coeff m‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];unfold Jacobi.normSq amp;dsimp;ring

/-- Sufficient test stated directly using real physical circle parameters.
The sign may be negative, even when the frame rotation reverses both
the tangent and the orientation of the plane. -/
theorem phase_amplitudes (p q : Λ) (δ s : ℝ) (hs : s=1 ∨ s= -1)
    (H : ∀ t : ℝ,onCircle q (t:AddCircle T₀)=onCircle p ((s*t+δ:ℝ):AddCircle T₀))
    (hreal : ∀t : ℝ,conj (onCircle p t)=onCircle p t) (m : ℕ) :
    Jacobi.normSq (amp q m)=Jacobi.normSq (amp p m) := by
  have real0 (x : S) : conj (onCircle p x)=onCircle p x :=
    QuotientAddGroup.induction_on x hreal
  rw [amp_norm_eq,amp_norm_eq,←actual_fourierCoeff q,←actual_fourierCoeff p]
  suffices M : ‖fourierCoeff (onCircle q) (m:ℤ)‖=‖fourierCoeff (onCircle p) (m:ℤ)‖ by rw [M]
  rcases hs with rfl|rfl
  · have eq : onCircle q=fun x : S ↦ onCircle p (x+δ) := by
      funext x;induction x using QuotientAddGroup.induction_on with
      | _ t => simpa only [one_mul,AddCircle.coe_add] using H t
    rw [eq];exact phase_norm _ _ _
  · let f : S→ℂ := fun x ↦ onCircle p (x+δ)
    have eq : onCircle q=fun x : S ↦ f (-x) := by
      funext x;induction x using QuotientAddGroup.induction_on with
      | _ t => simpa only [f,neg_one_mul,AddCircle.coe_add,AddCircle.coe_neg] using H t
    rw [eq,reflected,phase_norm,real_symmetry _ real0]
#print axioms phase_amplitudes
end
end KiwiLean.S0002.CircleLaurent
