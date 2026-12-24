import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete nonellipsoidal obstruction along the equality interpolation.
Three exact circle sample values suffice; no degree/univariate identity
argument is needed. The analytic comparison and positive-girth endpoint
are separate. -/
namespace KiwiLean.S0002.EqualityCompanion
noncomputable section

def planeF (r : ℝ) : ℝ :=
  (-33318*r+169303*r^2-418243*r^3+551241*r^4-372659*r^5+101677*r^6)/1000

def pathF (s r : ℝ) : ℝ := (1-s)*r+s*planeF r

theorem distinct_sample (s : ℝ) :
    pathF s 1 ≠ pathF s (1/4) ∨ pathF s 1 ≠ pathF s (193/625) := by
  by_cases h1 : pathF s 1 = pathF s (1/4)
  · right
    intro h2
    norm_num [pathF,planeF] at h1 h2
    linarith
  · exact Or.inl h1

/-- The diagonal of every signed-permutation-invariant quadratic form is
constant, and every off-diagonal entry vanishes. -/
def quadratic (a b c d e f x y z : ℝ) : ℝ :=
  a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z

theorem quadratic_symmetry (a b c d e f : ℝ)
    (hx : ∀ x y z, quadratic a b c d e f (-x) y z = quadratic a b c d e f x y z)
    (hy : ∀ x y z, quadratic a b c d e f x (-y) z = quadratic a b c d e f x y z)
    (hxy : ∀ x y z, quadratic a b c d e f y x z = quadratic a b c d e f x y z)
    (hxz : ∀ x y z, quadratic a b c d e f z y x = quadratic a b c d e f x y z) :
    b=a ∧ c=a ∧ d=0 ∧ e=0 ∧ f=0 := by
  have hd := hx 1 1 0
  have he := hx 1 0 1
  have hf := hy 0 1 1
  have hb := hxy 1 0 0
  have hc := hxz 1 0 0
  norm_num [quadratic] at hd he hf hb hc
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- No single spherical radial value can agree with the three concrete
samples, for any nonzero perturbation parameter, even if s is arbitrary. -/
theorem no_common_radius (s ε a : ℝ) (hε : ε ≠ 0)
    (h0 : a*Real.exp (2*ε*pathF s 1)=1)
    (h1 : a*Real.exp (2*ε*pathF s (1/4))=1)
    (h2 : a*Real.exp (2*ε*pathF s (193/625))=1) : False := by
  have ha : a≠0 := by intro h; rw [h,zero_mul] at h0; norm_num at h0
  have h01 : Real.exp (2*ε*pathF s 1)=Real.exp (2*ε*pathF s (1/4)) :=
    mul_left_cancel₀ ha (h0.trans h1.symm)
  have h02 : Real.exp (2*ε*pathF s 1)=Real.exp (2*ε*pathF s (193/625)) :=
    mul_left_cancel₀ ha (h0.trans h2.symm)
  have hε2 : 2*ε ≠ 0 := mul_ne_zero (by norm_num) hε
  have h01' := mul_left_cancel₀ hε2 (Real.exp_injective h01)
  have h02' := mul_left_cancel₀ hε2 (Real.exp_injective h02)
  rcases distinct_sample s with h|h
  · exact h h01'
  · exact h h02'

def planeR (x y : ℝ) : ℝ := (3*(x^4+y^4)-1)/2

/-- The nonellipsoidal assertion for the actual radial path on the coordinate
plane, if an origin-centered quadratic ellipsoid had its sign/permutation
symmetries. Evaluating only three explicit unit vectors yields a contradiction. -/
theorem no_symmetric_ellipsoid (s ε a b c d e f : ℝ) (hε : ε ≠ 0)
    (hx : ∀ x y z, quadratic a b c d e f (-x) y z = quadratic a b c d e f x y z)
    (hy : ∀ x y z, quadratic a b c d e f x (-y) z = quadratic a b c d e f x y z)
    (hxy : ∀ x y z, quadratic a b c d e f y x z = quadratic a b c d e f x y z)
    (hxz : ∀ x y z, quadratic a b c d e f z y x = quadratic a b c d e f x y z)
    (hrad : ∀ x y : ℝ, x^2+y^2=1 →
      quadratic a b c d e f (Real.exp (ε*pathF s (planeR x y))*x)
        (Real.exp (ε*pathF s (planeR x y))*y) 0=1) : False := by
  obtain ⟨hb,hc,hd,he,hf⟩ := quadratic_symmetry a b c d e f hx hy hxy hxz
  have hsample (x y : ℝ) (hu : x^2+y^2=1) :
      a*Real.exp (2*ε*pathF s (planeR x y))=1 := by
    have H := hrad x y hu
    rw [hb,hc,hd,he,hf] at H
    simp only [quadratic,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,add_zero] at H
    calc
      _ = a*(Real.exp (ε*pathF s (planeR x y)))^2 := by
        rw [pow_two,← Real.exp_add]
        congr 2
        ring
      _ = a*(Real.exp (ε*pathF s (planeR x y)))^2 * (x^2+y^2) := by rw [hu,mul_one]
      _ = 1 := by convert H using 1 <;> ring
  have H0 := hsample 1 0 (by norm_num)
  have H2 := hsample (3/5) (4/5) (by norm_num)
  let t := Real.sqrt (1/2)
  have ht : t^2=1/2 := Real.sq_sqrt (by norm_num)
  have H1 := hsample t t (by linarith)
  have hplane : planeR t t=1/4 := by
    unfold planeR
    rw [show t^4=(t^2)^2 by ring,ht]
    norm_num
  rw [hplane] at H1
  norm_num [planeR] at H0 H2
  exact no_common_radius s ε a hε H0 H1 H2

end
end KiwiLean.S0002.EqualityCompanion
