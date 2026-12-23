import KiwiLean.S0002.JacobiModes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

/-! S0002: orthogonality of the real Fourier-amplitude inner product.

The actual functions are finite trigonometric sums with real amplitude
pairs. Integrating their product over [0,2π] gives π times the sum of the
coefficient dot products on their common positive frequencies. Thus the
normalization of the Jacobi-mode algebra is the analytic normalization
used by the manuscript. This is finite orthogonality; it does not assert
completeness of Fourier series for general smooth normal profiles. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0002.Jacobi
open Real MeasureTheory BigOperators

def harmonic (m : ℕ) (a : Amplitude) (t : ℝ) : ℝ :=
  a.1 * cos ((m:ℝ)*t) + a.2*sin ((m:ℝ)*t)

/-- Actual differentiation of a single positive or zero Fourier mode. -/
theorem harmonic_derivative (m : ℕ) (a : Amplitude) (t : ℝ) :
    HasDerivAt (harmonic m a) (harmonic m (derivative m a) t) t := by
  have h : HasDerivAt (fun x : ℝ => (m:ℝ)*x) (m:ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (m:ℝ)
  convert (h.cos.const_mul a.1).add (h.sin.const_mul a.2) using 1
  · rfl
  · unfold harmonic derivative
    ring

/-- Actual translation by a quarter of the common period agrees with
`rotate`, including the two different odd signs. -/
theorem harmonic_shift (m : ℕ) (a : Amplitude) (t : ℝ) :
    harmonic m a (t+π/2) = harmonic m (rotate m a) t := by
  have hn : (m:ℝ) = (m%4:ℕ)+4*(m/4:ℕ) := by exact_mod_cast (Nat.mod_add_div m 4).symm
  have hangle : (m:ℝ)*(t+π/2) = (m:ℝ)*t+(m%4:ℕ)*π/2+(m/4:ℕ)*(2*π) := by
    calc
      _ = (m:ℝ)*t+(m:ℝ)*π/2 := by ring
      _ = (m:ℝ)*t+((m%4:ℕ)+4*(m/4:ℕ))*π/2 := by rw [← hn]
      _ = _ := by ring
  unfold harmonic
  rw [hangle,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]
  have he : m%4 < 4 := Nat.mod_lt _ (by decide)
  by_cases h0 : m%4 = 0
  · simp [rotate,h0]
  by_cases h1 : m%4 = 1
  · simp [rotate,h1,cos_add_pi_div_two,sin_add_pi_div_two]
    ring
  by_cases h2 : m%4 = 2
  · have eq : (m:ℝ)*t+(2:ℝ)*π/2 = (m:ℝ)*t+π := by ring
    have hr : rotate m a = (-a.1,-a.2) := by norm_num [rotate,h2]
    rw [hr,h2,Nat.cast_ofNat,eq,cos_add_pi,sin_add_pi]
    ring
  have h3 : m%4 = 3 := by omega
  have eq : (m:ℝ)*t+(3:ℝ)*π/2 = ((m:ℝ)*t+π)+π/2 := by ring
  have hr : rotate m a = (-a.2,a.1) := by norm_num [rotate,h3]
  rw [hr,h3,Nat.cast_ofNat,eq,cos_add_pi_div_two,sin_add_pi_div_two,cos_add_pi,sin_add_pi]
  ring

private theorem cosInt (k : ℤ) :
    ∫ t in (0:ℝ)..2*π, cos ((k:ℝ)*t) = if k = 0 then 2*π else 0 := by
  by_cases h : k = 0
  · subst k
    simp
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h
  rw [ite_eq_right h,intervalIntegral.integral_comp_mul_left cos hk,integral_cos]
  have hs : sin ((k:ℝ)*(2*π)) = 0 := by
    rw [show (k:ℝ)*(2*π) = ((2*k:ℤ):ℝ)*π by push_cast; ring]
    exact sin_int_mul_pi _
  simp [hs]

private theorem sinInt (k : ℤ) : ∫ t in (0:ℝ)..2*π, sin ((k:ℝ)*t) = 0 := by
  by_cases h : k = 0
  · subst k
    simp
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h
  rw [intervalIntegral.integral_comp_mul_left sin hk,integral_sin]
  simp [cos_int_mul_two_pi]

/-- Product to sum for real amplitude pairs, with the sign of the
mixed sine term fixed by differentiating the cosine convention. -/
private theorem mode_product (m n : ℕ) (a b : Amplitude) (t : ℝ) :
    2*(harmonic m a t * harmonic n b t) =
      (dot a b)*cos (((m:ℤ)-(n:ℤ):ℤ)*t) +
      (a.1*b.1-a.2*b.2)*cos (((m:ℤ)+(n:ℤ):ℤ)*t) +
      (a.2*b.1-a.1*b.2)*sin (((m:ℤ)-(n:ℤ):ℤ)*t) +
      (a.2*b.1+a.1*b.2)*sin (((m:ℤ)+(n:ℤ):ℤ)*t) := by
  let x := (m:ℝ)*t
  let y := (n:ℝ)*t
  have h1 : (((m:ℤ)-(n:ℤ):ℤ):ℝ)*t = x-y := by push_cast; dsimp [x,y]; ring
  have h2 : (((m:ℤ)+(n:ℤ):ℤ):ℝ)*t = x+y := by push_cast; dsimp [x,y]; ring
  rw [h1,h2]
  change 2*((a.1*cos x+a.2*sin x)*(b.1*cos y+b.2*sin y)) = _
  calc
    _ = a.1*b.1*(2*cos x*cos y) + a.1*b.2*(2*sin y*cos x) +
      a.2*b.1*(2*sin x*cos y) + a.2*b.2*(2*sin x*sin y) := by ring
    _ = _ := by
      rw [two_mul_cos_mul_cos,two_mul_sin_mul_cos,two_mul_sin_mul_cos,two_mul_sin_mul_sin]
      rw [show y-x = -(x-y) by ring, show y+x = x+y by ring,sin_neg]
      unfold dot
      ring

/-- Exact pairing of individual positive-frequency Fourier modes. -/
theorem harmonic_pairing {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a b : Amplitude) :
    ∫ t in (0:ℝ)..2*π, harmonic m a t * harmonic n b t =
      if m = n then π * dot a b else 0 := by
  let c1 : ℝ → ℝ := fun t => dot a b * cos (((m:ℤ)-(n:ℤ):ℤ)*t)
  let c2 : ℝ → ℝ := fun t => (a.1*b.1-a.2*b.2)*cos (((m:ℤ)+(n:ℤ):ℤ)*t)
  let c3 : ℝ → ℝ := fun t => (a.2*b.1-a.1*b.2)*sin (((m:ℤ)-(n:ℤ):ℤ)*t)
  let c4 : ℝ → ℝ := fun t => (a.2*b.1+a.1*b.2)*sin (((m:ℤ)+(n:ℤ):ℤ)*t)
  have h1 : IntervalIntegrable c1 volume 0 (2*π) := (show Continuous c1 from by dsimp [c1]; fun_prop).intervalIntegrable _ _
  have h2 : IntervalIntegrable c2 volume 0 (2*π) := (show Continuous c2 from by dsimp [c2]; fun_prop).intervalIntegrable _ _
  have h3 : IntervalIntegrable c3 volume 0 (2*π) := (show Continuous c3 from by dsimp [c3]; fun_prop).intervalIntegrable _ _
  have h4 : IntervalIntegrable c4 volume 0 (2*π) := (show Continuous c4 from by dsimp [c4]; fun_prop).intervalIntegrable _ _
  have hprod : 2*(∫ t in (0:ℝ)..2*π, harmonic m a t * harmonic n b t) =
      (∫ t in (0:ℝ)..2*π, c1 t+c2 t+c3 t+c4 t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact mode_product m n a b t
  rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2] at hprod
  dsimp only [c1,c2,c3,c4] at hprod
  simp only [intervalIntegral.integral_const_mul,cosInt,sinInt,mul_zero,add_zero] at hprod
  have hk : (m:ℤ)+(n:ℤ) ≠ 0 := by omega
  rw [ite_eq_right hk,mul_zero,add_zero] at hprod
  by_cases he : m = n
  · subst n
    rw [ite_eq_left rfl]
    simp at hprod
    linarith
  · have hh : (m:ℤ)-(n:ℤ) ≠ 0 := by omega
    rw [ite_eq_right hh,mul_zero] at hprod
    rw [ite_eq_right he]
    linarith

def expansion (S : Finset ℕ) (a : ℕ → Amplitude) (t : ℝ) : ℝ :=
  ∑ m ∈ S, harmonic m (a m) t

theorem expansion_pairing (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m)
    (a b : ℕ → Amplitude) :
    ∫ t in (0:ℝ)..2*π, expansion S a t * expansion S b t =
      π * ∑ m ∈ S, dot (a m) (b m) := by
  unfold expansion
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finsetSum]
    · have hterm (n : ℕ) (hn : n ∈ S) := harmonic_pairing (hS m hm) (hS n hn) (a m) (b n)
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro hh; contradiction
    · intro n _
      exact (show Continuous (fun t => harmonic m (a m) t * harmonic n (b n) t) from by unfold harmonic; fun_prop).intervalIntegrable _ _
  · intro m _
    exact (show Continuous (fun t => ∑ n ∈ S, harmonic m (a m) t * harmonic n (b n) t) from by unfold harmonic; fun_prop).intervalIntegrable _ _

#print axioms harmonic_derivative
#print axioms harmonic_shift
#print axioms harmonic_pairing
#print axioms expansion_pairing
end KiwiLean.S0002.Jacobi
end
