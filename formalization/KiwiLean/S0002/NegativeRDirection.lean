import KiwiLean.S0002.PerturbationPolynomial
import KiwiLean.S0002.FiniteVariation
import Mathlib.Data.Fin.VecNotation

/-! Opposite direction for the non-Euclidean equality companion: in the
actual plane x+y+z=0 the quartic is constant, and its normal derivative is
one pure third harmonic. The explicit optimal normal gives −2π. -/
namespace KiwiLean.S0002.NegativeRDirection
noncomputable section
open Real Perturbation Jacobi
abbrev Vec := V ℝ
def ea : ℝ := sqrt 2/2
def eb : ℝ := sqrt 6/6
def en : ℝ := sqrt 3/3
def base (θ : ℝ) : Vec := ![ea*cos θ+eb*sin θ,-ea*cos θ+eb*sin θ,-2*eb*sin θ]
def normal : Vec := ![en,en,en]
def quartic (x : Vec) : ℝ := rIn (1/2) x
private lemma squares : ea^2=1/2 ∧ eb^2=1/6 ∧ en^2=1/3 := by
  norm_num [ea,eb,en,div_pow,Real.sq_sqrt]
private theorem coeffTriple : 6*en*eb=sqrt 2 := by
  have pos : 0≤6*en*eb := by dsimp [en,eb];positivity
  have R : (6*en*eb)^2=2 := by rw [mul_pow,mul_pow,squares.2.2,squares.2.1];norm_num
  rw [←Real.sqrt_sq pos,R]

theorem base_equator (θ : ℝ) : base θ 0 + base θ 1 + base θ 2=0 ∧
    (base θ 0)^2+(base θ 1)^2+(base θ 2)^2=1 := by
  have tr := sin_sq_add_cos_sq θ
  dsimp [base]
  constructor
  · ring
  · calc
      _ = 2*ea^2*cos θ^2+6*eb^2*sin θ^2 := by ring
      _=1 := by rw [squares.1,squares.2.1];linarith

theorem actual_quartic (θ : ℝ) : quartic (base θ)=1/4 := by
  obtain ⟨hz,hu⟩:=base_equator θ
  let x:=base θ 0;let y:=base θ 1;let z:=base θ 2
  change (1/2:ℝ)*(3*(x^4+y^4+z^4)-1)=1/4
  change x+y+z=0 at hz;change x^2+y^2+z^2=1 at hu
  have Z : z= -x-y := by linarith
  have eq : 2*(x^4+y^4+z^4)=(x^2+y^2+z^2)^2 := by rw [Z];ring
  rw [hu] at eq;linarith

private theorem actual_rderiv (x n : Vec) : fderiv ℝ quartic x n = drIn (1/2) x n := by
  let u (a : ℝ) : Vec := fun i ↦ x i+a*n i
  have ui (i) : HasDerivAt (fun a : ℝ ↦ u a i) (n i) 0 := by
    simpa [u] using (hasDerivAt_id (0:ℝ)).mul_const (n i) |>.const_add (x i)
  have du := hasDerivAt_pi.mpr ui
  have u0 : u 0=x := by ext i; simp [u]
  have A := ((((ui 0).pow 4).add ((ui 1).pow 4)).add ((ui 2).pow 4)).const_mul 3
  have B := (A.sub_const 1).const_mul (1/2:ℝ)
  have F : Differentiable ℝ quartic := by unfold quartic rIn; fun_prop
  have K := (F (u 0)).hasFDerivAt.comp_hasDerivAt 0 du
  have r : HasDerivAt (quartic ∘ u) (drIn (1/2) x n) 0 := by
    convert B using 1 <;> first | rfl | (dsimp [drIn,u]; ring)
  rw [u0] at K; exact K.unique r

theorem actual_normal_third_mode (θ : ℝ) :
    fderiv ℝ quartic (base θ) normal = sqrt 2 * sin (3*θ) := by
  rw [actual_rderiv,Real.sin_three_mul]
  let c:=cos θ;let s:=sin θ
  have sc : c^2=1-s^2 := by dsimp [c,s];linarith [sin_sq_add_cos_sq θ]
  dsimp [drIn,base,normal]
  change _=sqrt 2*(3*s-4*s^3)
  calc
    _ = 36*en*eb*(ea^2*c^2*s-eb^2*s^3) := by dsimp [c,s];ring
    _ = (6*en*eb)*(3*s-4*s^3) := by rw [squares.1,squares.2.1,sc];ring
    _ = _ := by rw [coeffTriple]

theorem trial_value : functional {3} (fun _ ↦ (0,0)) (fun _ ↦ (0,sqrt 2))
      (fun _ ↦ (0,-sqrt 2/2)) = -2*π := by
  rw [functional_exact _ (by simp)]
  norm_num [energy,oddEnergy,kinetic,force,rotate,derivative,add,dot,normSq]
  rw [show -(2*π)=π*(-2) by ring]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

#print axioms actual_quartic
#print axioms actual_normal_third_mode
#print axioms trial_value
end
end KiwiLean.S0002.NegativeRDirection
