import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# S0002: exact Fourier-mode quadratic minimization

For a real frequency `m`, pairs are the real cosine/sine amplitudes.
The normalized Euclidean dot product on these pairs is the integral
of the corresponding pair of harmonics divided by π. Multiplication
by `m` times the quarter-turn implements differentiation. Translation
by π/2 acts by the four possible signed coordinate permutations.
The following algebraic theorem checks the complete-square step in
(2) and every coefficient in (4), including the missing low modes.
It does not establish the analytic harmonic expansion or the geodesic
second-variation identity in (1), nor the finite grid inequalities.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0002.Jacobi
open BigOperators
abbrev Amplitude := ℝ × ℝ

def normSq (a : Amplitude) := a.1^2 + a.2^2
def dot (a b : Amplitude) := a.1*b.1 + a.2*b.2
def sub (a b : Amplitude) : Amplitude := (a.1-b.1,a.2-b.2)
def add (a b : Amplitude) : Amplitude := (a.1+b.1,a.2+b.2)
def scale (t : ℝ) (a : Amplitude) : Amplitude := (t*a.1,t*a.2)

def rotate (m : ℕ) (a : Amplitude) : Amplitude :=
  if m%4 = 0 then a else if m%4 = 1 then (a.2,-a.1)
    else if m%4 = 2 then (-a.1,-a.2) else (-a.2,a.1)

def derivative (m : ℕ) (a : Amplitude) : Amplitude := ((m:ℝ)*a.2,-(m:ℝ)*a.1)

def force (m : ℕ) (a : Amplitude) : Amplitude := add a (derivative m (rotate m a))

def evenEnergy (m : ℕ) (f : Amplitude) : ℝ :=
  normSq (sub f (rotate m f))/2 + normSq (derivative m f)/2 +
    dot (derivative m f) (derivative m (rotate m f))

def evenWeight (m : ℕ) : ℝ :=
  if m%4 = 0 then 3*(m:ℝ)^2/2 else 2-(m:ℝ)^2/2

theorem even_energy (m : ℕ) (hm : m%2 = 0) (f : Amplitude) :
    evenEnergy m f = evenWeight m * normSq f := by
  by_cases hz : m%4 = 0
  · simp [evenEnergy,evenWeight,rotate,hz,normSq,sub,dot,derivative]
    ring
  · have hh : m%4 = 2 := by omega
    simp [evenEnergy,evenWeight,rotate,hh,normSq,sub,dot,derivative]
    ring

def multiplier (m : ℕ) : ℝ := if m%4 = 1 then 1-(m:ℝ) else 1+(m:ℝ)

theorem odd_force (m : ℕ) (hm : m%2 = 1) (a : Amplitude) :
    force m a = scale (multiplier m) a := by
  have hn : m%4 ≠ 0 := by omega
  have hh : m%4 ≠ 2 := by omega
  by_cases h : m%4 = 1
  · simp [force,rotate,multiplier,h,add,derivative,scale]
    constructor <;> ring
  · simp [force,rotate,multiplier,hn,h,hh,add,derivative,scale]
    constructor <;> ring

def kinetic (m : ℕ) : ℝ := (m:ℝ)^2-1

def oddEnergy (m : ℕ) (a η : Amplitude) : ℝ := kinetic m/2 * normSq η + dot (force m a) η

def oddWeight (m : ℕ) : ℝ :=
  if m%4 = 1 then -((m:ℝ)-1)/(2*((m:ℝ)+1))
    else -((m:ℝ)+1)/(2*((m:ℝ)-1))

theorem kinetic_pos (m : ℕ) (hm : 3 ≤ m) : 0 < kinetic m := by
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  unfold kinetic
  nlinarith

theorem odd_weight (m : ℕ) (hm : 3 ≤ m) :
    oddWeight m = -(multiplier m)^2/(2*kinetic m) := by
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : kinetic m ≠ 0 := (kinetic_pos m hm).ne'
  have h₁ : (m:ℝ)+1 ≠ 0 := by linarith
  have h₂ : (m:ℝ)-1 ≠ 0 := by linarith
  by_cases he : m%4 = 1
  · rw [oddWeight,ite_eq_left he,multiplier,ite_eq_left he]
    field_simp
    unfold kinetic
    ring
  · rw [oddWeight,ite_eq_right he,multiplier,ite_eq_right he]
    field_simp
    unfold kinetic
    ring

/-- The Jacobi correction is exactly the claimed frequency weight plus
one manifestly nonnegative quadratic. -/
theorem odd_energy_square (m : ℕ) (hm : m%2 = 1) (h3 : 3 ≤ m) (a η : Amplitude) :
    oddEnergy m a η = oddWeight m * normSq a +
      kinetic m/2 * normSq (add η (scale (multiplier m / kinetic m) a)) := by
  have h₀ : kinetic m ≠ 0 := (kinetic_pos m h3).ne'
  rw [oddEnergy,odd_force m hm,odd_weight m h3]
  unfold dot normSq add scale
  field_simp
  ring

def optimumMode (m : ℕ) (a : Amplitude) : Amplitude := scale (-multiplier m/kinetic m) a

theorem odd_lower (m : ℕ) (hm : m%2=1) (h3 : 3 ≤ m) (a η : Amplitude) :
    oddWeight m * normSq a ≤ oddEnergy m a η := by
  rw [odd_energy_square m hm h3]
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg (kinetic_pos m h3).le (by norm_num)) (by unfold normSq; positivity)

theorem odd_attains (m : ℕ) (hm : m%2=1) (h3 : 3 ≤ m) (a : Amplitude) :
    oddEnergy m a (optimumMode m a) = oddWeight m * normSq a := by
  rw [odd_energy_square m hm h3]
  have hz : add (optimumMode m a) (scale (multiplier m/kinetic m) a) = (0,0) := by
    change ((-multiplier m/kinetic m)*a.1+(multiplier m/kinetic m)*a.1,
      (-multiplier m/kinetic m)*a.2+(multiplier m/kinetic m)*a.2) = _
    congr 1 <;> rw [neg_div] <;> ring
  simp [hz,normSq]

/-- Omitted frequencies in (4): the constant, the second harmonic and
the first Jacobi (normal rotation) harmonic contribute zero. -/
theorem zero_mode (a : Amplitude) : evenEnergy 0 a = 0 := by
  rw [even_energy 0 (by decide)]
  norm_num [evenWeight]

theorem second_mode (a : Amplitude) : evenEnergy 2 a = 0 := by
  rw [even_energy 2 (by decide)]
  norm_num [evenWeight]

theorem first_mode (a η : Amplitude) : oddEnergy 1 a η = 0 := by
  rw [oddEnergy,odd_force 1 (by decide)]
  norm_num [kinetic,multiplier,scale,dot]

def energy (S : Finset ℕ) (F A η : ℕ → Amplitude) : ℝ :=
  ∑ m ∈ S, if m%2 = 0 then evenEnergy m (F m) else oddEnergy m (A m) (η m)

def reduced (S : Finset ℕ) (F A : ℕ → Amplitude) : ℝ :=
  ∑ m ∈ S, if m%2 = 0 then evenWeight m * normSq (F m) else oddWeight m * normSq (A m)

/-- Simultaneous minimum of the Fourier-amplitude quadratic over every
normal profile's amplitudes. The frequencies of the profile may include
all the selected odd modes, and their optimal amplitudes are explicit. -/
theorem reduced_minimum (S : Finset ℕ) (hs : ∀ m ∈ S, 3 ≤ m) (F A : ℕ → Amplitude) :
    (∀ η, reduced S F A ≤ energy S F A η) ∧
      energy S F A (fun m => optimumMode m (A m)) = reduced S F A := by
  constructor
  · intro η
    apply Finset.sum_le_sum
    intro m hm
    by_cases h : m%2 = 0
    · simp [h,even_energy m h]
    have he : m%2 = 1 := by omega
    simp only [h,ite_false]
    exact odd_lower m he (hs m hm) _ _
  · apply Finset.sum_congr rfl
    intro m hm
    by_cases h : m%2 = 0
    · simp [h,even_energy m h]
    have he : m%2 = 1 := by omega
    simp only [h,ite_false]
    exact odd_attains m he (hs m hm) _

#print axioms even_energy
#print axioms odd_energy_square
#print axioms reduced_minimum
#print axioms zero_mode
#print axioms first_mode
#print axioms second_mode
end KiwiLean.S0002.Jacobi
