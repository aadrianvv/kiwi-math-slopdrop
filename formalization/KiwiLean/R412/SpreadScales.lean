import KiwiLean.R412.SpreadGap

/-!
# R412: the exact constants in the spread schedule

The short threshold is r = ℓD. The jump of one level pays for
the entire mesh range in §2. Polynomial factors in the topology
are bounded before evaluating the fiftieth power.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Spread

def radix (h : ℕ) : ℝ := 10^50 * ((h:ℝ)+1)^50
def locality (h : ℕ) : ℝ := 10^9 * (1000*((h:ℝ)+1)^4+1)^4
def unit (h : ℕ) (r : ℝ) := 10^6 * (h:ℝ)^2 * r
def marker (h : ℕ) (r : ℝ) := 10^8 * locality h * unit h r

variable {h : ℕ} {r D : ℝ}

theorem radix_min (h : ℕ) : 11*((h:ℝ)+1)+2 ≤ radix h := by
  have ha : 1 ≤ (h:ℝ)+1 := by simp
  have hb : (h:ℝ)+1 ≤ ((h:ℝ)+1)^50 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ ha (by decide : 1 ≤ 50))
  unfold radix
  linarith

theorem radix_one (h : ℕ) : 1 ≤ radix h := by linarith [radix_min h,Nat.cast_nonneg (α := ℝ) h]

theorem locality_one (h : ℕ) : 1 ≤ locality h := by
  have h₀ : 0 ≤ 1000*((h:ℝ)+1)^4 := by positivity
  have h₁ := one_le_pow₀ (n := 4) (le_add_of_nonneg_left h₀ : 1 ≤ 1000*((h:ℝ)+1)^4+1)
  unfold locality
  linarith

theorem locality_max (h : ℕ) : locality h ≤ 10^25 * ((h:ℝ)+1)^16 := by
  let a := (h:ℝ)+1
  have ha : 1 ≤ a := by simp [a]
  have hb : 1000*a^4+1 ≤ 10^4*a^4 := by linarith [one_le_pow₀ (n := 4) ha]
  calc
    locality h ≤ 10^9 * (10^4*a^4)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num)
    _ = 10^25 * a^16 := by ring

theorem unit_min (hh : 2 ≤ h) (hr : 0 ≤ r) :
    10*((h:ℝ)+1)*r ≤ unit h r := by
  have ha : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  exact mul_le_mul_of_nonneg_right (by nlinarith : 10*((h:ℝ)+1) ≤ 10^6*(h:ℝ)^2) hr

theorem marker_min (hh : 2 ≤ h) (hr : 0 ≤ r) :
    10*((h:ℝ)+1)*r ≤ marker h r := by
  refine (unit_min hh hr).trans (le_mul_of_one_le_left (by unfold unit; positivity) ?_)
  linarith [locality_one h]

theorem marker_max (h : ℕ) (hr : 0 ≤ r) :
    2*1100000*marker h r ≤ radix h*r := by
  let a := (h:ℝ)+1
  have ha : 1 ≤ a := by simp [a]
  have hb : (h:ℝ)^2 ≤ a^2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  have hc : locality h * (h:ℝ)^2 ≤ (10^25*a^16) * a^2 :=
    mul_le_mul (locality_max h) hb (by positivity) (by positivity)
  have he : 2*1100000*10^8*10^6 * (locality h * (h:ℝ)^2) ≤ 10^50*a^50 := by
    calc
      _ ≤ 2*1100000*10^8*10^6 * (10^25*a^16 * a^2) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = 22*10^44 * a^18 := by ring
      _ ≤ 10^50*a^50 := mul_le_mul (by norm_num) (pow_le_pow_right₀ ha (by decide : 18 ≤ 50))
        (by positivity) (by norm_num)
  rw [marker,unit]
  convert mul_le_mul_of_nonneg_right he hr using 1
  · ring
  rfl

theorem old_length {i : ℕ} {l : ℝ} (hh : radix h*radix h^i-2 < l) :
    11*((h:ℝ)+1) ≤ l := by
  have hf := radix_one h
  have hl := le_mul_of_one_le_right (zero_le_one.trans hf) (one_le_pow₀ (n := i) hf)
  linarith [radix_min h]

end Spread
end KiwiLean.R412.Routing
