import KiwiLean.S0002.AntiperiodicGap
import Mathlib.Algebra.Polynomial.Laurent

/-! Read back the genuine Fourier amplitudes of the displayed polynomial,
not just the output of a coefficient table.  The oriented circle variable
is z=exp(iθ); a positive Laurent coefficient c gives (2 re c,-2 im c). -/
namespace KiwiLean.S0002.CircleLaurent
noncomputable section
open Real Complex MeasureTheory LaurentPolynomial
open scoped ComplexConjugate
abbrev Λ := LaurentPolynomial ℂ
abbrev T₀ := Spectral.period
local instance : Fact (0<T₀) := ⟨by positivity⟩

def onCircle (p : Λ) (x : AddCircle T₀) : ℂ :=
  eval₂ (RingHom.id _) (Circle.toUnits (AddCircle.toCircle x)) p

@[simp] theorem eval_const (a : ℂ) (x : AddCircle T₀) : onCircle (C a) x=a := eval₂_C ..
@[simp] theorem eval_monomial (n : ℤ) (x : AddCircle T₀) : onCircle (T n) x=fourier n x := by
  rw [onCircle,eval₂_T,← map_zpow,← AddCircle.toCircle_zsmul]; rfl

private theorem cmt (a : ℂ) (n : ℤ) :
    onCircle (C a*T n) = fun x ↦ a*fourier n x := by
  funext x; change eval₂ _ _ (C a * T n) = _
  rw [map_mul]; exact congrArg₂ (·*·) (eval_const a x) (eval_monomial n x)

private theorem pls (p q : Λ) : onCircle (p+q) = onCircle p+onCircle q :=
  funext fun _ ↦ map_add _ _ _

theorem continuous_onCircle (p : Λ) : Continuous (onCircle p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [pls]; exact hp.add hq
  | C_mul_T n a => rw [cmt]; exact continuous_const.mul (fourier n).continuous

/-- Laurent multiplication, with no quadrature or interpolation assumption,
recovers the exact Bochner/Fourier integral coefficient. -/
theorem actual_fourierCoeff (p : Λ) (n : ℤ) : fourierCoeff (onCircle p) n=p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [pls,fourierCoeff.add ((continuous_onCircle p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_onCircle q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact congrArg₂ (·+·) hp hq
  | C_mul_T k a =>
    rw [cmt,fourierCoeff.const_mul, fourierCoeff_fourier,← single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]
    by_cases h : k=n
    · subst k;simp
    · simp [Ne.symm h]

def circleCoordinate (e g : ℝ) : Λ :=
  C (((e:ℂ)-g*I)/2)*T 1 + C (((e:ℂ)+g*I)/2)*T (-1)

theorem character (θ : ℝ) (n : ℤ) : fourier n (θ:AddCircle T₀) =
    (Real.cos ((n:ℝ)*θ):ℂ)+Real.sin ((n:ℝ)*θ)*I := by
  rw [fourier_coe_apply,← Complex.exp_ofReal_mul_I]; congr 1
  have p : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [p]
private theorem first (θ : ℝ) : fourier 1 (θ:AddCircle T₀) = (Real.cos θ:ℂ)+Real.sin θ*I := by simpa using character θ 1

theorem eval_coordinate (e g θ : ℝ) :
    onCircle (circleCoordinate e g) (θ:AddCircle T₀) = ((e*Real.cos θ+g*Real.sin θ:ℝ):ℂ) := by
  unfold circleCoordinate
  rw [pls,Pi.add_apply,cmt,cmt]
  dsimp only
  rw [fourier_neg,first]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_add,Complex.ofReal_mul]
  ring_nf; simp

/-- Positive mode real amplitude of a unit-circle Laurent polynomial. -/
def amp (p : Λ) (m : ℕ) : ℝ×ℝ := (2*(p.coeff m).re,-2*(p.coeff m).im)

theorem physical_coeff (f : ℝ→ℝ) (p : Λ) (eq : ∀ t : ℝ, (f t:ℂ)=onCircle p t)
    (m : ℤ) : Spectral.coeff f m = p.coeff m := by
  rw [← actual_fourierCoeff p, Spectral.coeff,fourierCoeffOn_eq_integral,
    fourierCoeff_eq_intervalIntegral _ _ 0,sub_zero,zero_add]
  simp_rw [eq]
theorem physical_amp (f : ℝ→ℝ) (p : Λ) (eq : ∀ t : ℝ, (f t:ℂ)=onCircle p t)
    (hi : IntervalIntegrable f volume 0 T₀) (m : ℕ) :
    amp p m=(Spectral.cosine f m/π,Spectral.sine f m/π) := by
  have K := physical_coeff f p eq m
  rw [Spectral.coeff_pair hi] at K
  rw [amp,←K]; ext <;> simp [Complex.real_smul] <;> field_simp [Real.pi_ne_zero]

#print axioms actual_fourierCoeff
#print axioms physical_amp
end
end KiwiLean.S0002.CircleLaurent
