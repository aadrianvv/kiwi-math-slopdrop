import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Concrete 18-term octahedral perturbation; its true normal derivative and
its operation over arbitrary rings are defined with the same term data. -/
namespace KiwiLean.S0002.Perturbation
noncomputable section
abbrev Term := ℕ × ℕ × ℤ
abbrev V (R : Type*) := Fin 3 → R

def terms : List Term := [
 (0,1,-6249), (0,2,631), (0,3,9594), (0,4,-6558),
 (1,0,-33318), (1,1,73021), (1,2,-20151), (1,3,-25018),
 (2,0,169303), (2,1,-268088), (2,2,69638),
 (3,0,-418243), (3,1,398904), (3,2,-67179),
 (4,0,551241), (4,1,-215909), (5,0,-372659), (6,0,101677)]

variable {R S : Type*} [CommRing R] [CommRing S]
def poly (r t : R) : List Term → R
  | [] => 0
  | (i,j,a)::l => a*(r^i*t^j)+poly r t l

def dpoly (r t dr dt : R) : List Term → R
  | [] => 0
  | (i,j,a)::l => a*((i:R)*r^(i-1)*dr*t^j+r^i*((j:R)*t^(j-1)*dt))+dpoly r t dr dt l

def rIn (h : R) (x : V R) := h*(3*(x 0^4+x 1^4+x 2^4)-1)
def tIn (x : V R) := 27*(x 0^2*x 1^2*x 2^2)
def drIn (h : R) (x n : V R) := h*(12*(x 0^3*n 0+x 1^3*n 1+x 2^3*n 2))
def dtIn (x n : V R) := 54*(x 0*n 0*x 1^2*x 2^2 + x 0^2*x 1*n 1*x 2^2 + x 0^2*x 1^2*x 2*n 2)
def fIn (h s : R) (x : V R) := s*poly (rIn h x) (tIn x) terms
def aIn (h s : R) (x n : V R) := s*dpoly (rIn h x) (tIn x) (drIn h x n) (dtIn x n) terms

theorem map_poly (φ : R →+* S) (r t : R) (l : List Term) :
    φ (poly r t l)=poly (φ r) (φ t) l := by
  induction l with
  | nil => simp [poly]
  | cons a l ih => obtain ⟨i,j,a⟩ := a; simp [poly,ih]

theorem map_dpoly (φ : R →+* S) (r t dr dt : R) (l : List Term) :
    φ (dpoly r t dr dt l)=dpoly (φ r) (φ t) (φ dr) (φ dt) l := by
  induction l with
  | nil => simp [dpoly]
  | cons a l ih => obtain ⟨i,j,a⟩ := a; simp [dpoly,ih]

theorem map_fIn (φ : R →+* S) (h s : R) (x : V R) :
    φ (fIn h s x)=fIn (φ h) (φ s) (φ ∘ x) := by simp [fIn,map_poly,rIn,tIn,map_ofNat]

theorem map_aIn (φ : R →+* S) (h s : R) (x n : V R) :
    φ (aIn h s x n)=aIn (φ h) (φ s) (φ ∘ x) (φ ∘ n) := by simp [aIn,map_dpoly,rIn,tIn,drIn,dtIn,map_ofNat]

def perturbation (x : V ℝ) : ℝ := fIn (1/2) (1/1000) x

theorem poly_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r t : X→ℝ) {k : WithTop ℕ∞} (hr : ContDiff ℝ k r) (ht : ContDiff ℝ k t) (l : List Term) :
    ContDiff ℝ k (fun x ↦ poly (r x) (t x) l) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih => obtain ⟨i,j,a⟩ := a; exact (contDiff_const.mul ((hr.pow i).mul (ht.pow j))).add ih

theorem smooth_perturbation (k : WithTop ℕ∞) : ContDiff ℝ k perturbation := by
  unfold perturbation fIn
  apply contDiff_const.mul
  apply poly_smooth
  · unfold rIn; fun_prop
  · unfold tIn; fun_prop

theorem dpoly_actual {r t : ℝ→ℝ} {a dr dt : ℝ} (hr : HasDerivAt r dr a)
    (ht : HasDerivAt t dt a) (l : List Term) : HasDerivAt
      (fun x ↦ poly (r x) (t x) l) (dpoly (r a) (t a) dr dt l) a := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons x l ih =>
    obtain ⟨i,j,x⟩ := x
    have H := (((hr.pow i).mul (ht.pow j)).const_mul (x:ℝ)).add ih
    exact H

/-- Genuine directional derivative, with the same formula also evaluable in
any commutative ring, including Laurent polynomials. -/
theorem actual_normal (x n : V ℝ) : fderiv ℝ perturbation x n = aIn (1/2) (1/1000) x n := by
  let u (a : ℝ) : V ℝ := fun i ↦ x i+a*n i
  have ui (i) : HasDerivAt (fun a : ℝ ↦ u a i) (n i) 0 := by
    simpa [u] using (hasDerivAt_id (0:ℝ)).mul_const (n i) |>.const_add (x i)
  have du : HasDerivAt u n 0 := hasDerivAt_pi.mpr ui
  have u0 : u 0=x := by ext i; simp [u]
  have r : HasDerivAt (fun a ↦ rIn (1/2) (u a)) (drIn (1/2) x n) 0 := by
    have A := ((((ui 0).pow 4).add ((ui 1).pow 4)).add ((ui 2).pow 4)).const_mul 3
    have B := (A.sub_const 1).const_mul (1/2:ℝ)
    convert B using 1 <;> first | rfl | (simp [drIn,u]; ring)
  have t : HasDerivAt (fun a ↦ tIn (u a)) (dtIn x n) 0 := by
    have B := ((((ui 0).pow 2).mul ((ui 1).pow 2)).mul ((ui 2).pow 2)).const_mul 27
    convert B using 1 <;> first | rfl | (simp [dtIn,u]; ring)
  have A := (dpoly_actual r t terms).const_mul (1/1000:ℝ)
  have df := ((smooth_perturbation 1).differentiable (by simp)) (u 0) |>.hasFDerivAt
  have B := df.comp_hasDerivAt 0 du
  rw [u0] at B A
  exact B.unique A

#print axioms map_aIn
#print axioms actual_normal
end
end KiwiLean.S0002.Perturbation
