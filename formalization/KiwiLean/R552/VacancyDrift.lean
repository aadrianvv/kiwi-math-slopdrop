import KiwiLean.R552.VacancyLaw

/-!
# Reversible two-block drift inequalities

Write u,v for the vacancy counts and put A = (d−v)u², B = (d−u)v².
By inverse insertion these are the two rates of a reversible move.
Consequently the weighted average of
`A(u−v−1) − B(u−v+1)` vanishes even after multiplication by an arbitrary
function of u+v. Two rational test functions give both second-moment
bounds without conditional probability or hypergeometric sums.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {q : ℕ}

lemma law_add (d k : ℕ) (f g : (Fin q → ℕ) → ℝ) :
    law d k (fun j => f j + g j) = law d k f + law d k g := by
  simp only [law,mul_add,sum_add_distrib]

lemma law_sub (d k : ℕ) (f g : (Fin q → ℕ) → ℝ) :
    law d k (fun j => f j - g j) = law d k f - law d k g := by
  simp only [law,mul_sub,sum_sub_distrib]

lemma law_mul (d k : ℕ) (c : ℝ) (f : (Fin q → ℕ) → ℝ) :
    law d k (fun j => c * f j) = c * law d k f := by
  simp only [law,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma law_div (d k : ℕ) (c : ℝ) (f : (Fin q → ℕ) → ℝ) :
    law d k (fun j => f j / c) = law d k f / c := by
  simp only [law,sum_div,mul_div_assoc]

def drift (d u v : ℝ) : ℝ :=
  (d-v)*u^2*(u-v-1) - (d-u)*v^2*(u-v+1)

theorem reversible (d k : ℕ) {a b : Fin q} (hab : a ≠ b) (F : ℝ → ℝ) :
    law d k (fun j => drift d (vac d j a) (vac d j b) * F (vac d j a + vac d j b)) = 0 := by
  cases k with
  | zero => simp [law,vac,drift]
  | succ k =>
    let L (j : Fin q → ℕ) := vac d j a ^ 2 * (vac d j a - vac d j b - 1) *
      F (vac d j a + vac d j b)
    let R (j : Fin q → ℕ) := vac d j b ^ 2 * (vac d j a - vac d j b + 1) *
      F (vac d j a + vac d j b)
    have h : law d (k+1) (fun j => (j b : ℝ) * L j) =
        law d (k+1) (fun j => (j a : ℝ) * R j) := by
      rw [law_mark,law_mark]
      apply congrArg (law d k)
      funext j
      simp only [L,R,vac,bump,Pi.add_apply,hab.symm,hab,ite_false,ite_true,
        Nat.cast_add,Nat.cast_one,add_zero]
      ring_nf
    rw [← sub_eq_zero,← law_sub] at h
    convert h using 2
    funext j
    unfold drift L R vac
    ring

private def divisor (d S : ℝ) : ℝ := S*(4*d-S+1)/4

private lemma drift_upper {d u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ d) (hv' : v ≤ d) :
    (u-v)^2 - (u+v) ≤ drift d u v * (divisor d (u+v))⁻¹ := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h0 : u = 0 := by linarith
    have h1 : v = 0 := by linarith
    simp [h0,h1,drift]
  have hp : 0 < 4*d - (u+v) + 1 := by linarith
  have hc : 0 < divisor d (u+v) := div_pos (mul_pos h hp) (by norm_num)
  rw [← div_eq_mul_inv,le_div_iff₀ hc]
  unfold divisor drift
  nlinarith [sq_nonneg ((u-v)^2 - (u+v)), mul_nonneg (hu.trans hu') (mul_nonneg hu hv)]

private lemma drift_lower {d u v : ℝ} (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    drift d u v * (d*(u+v))⁻¹ ≤ (u-v)^2 - ((u+v)/2 - u*v/d) := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h0 : u = 0 := by linarith
    have h1 : v = 0 := by linarith
    simp [h0,h1,drift]
  rw [← div_eq_mul_inv,div_le_iff₀ (mul_pos hd h)]
  have he : u*v/d * (d*(u+v)) = u*v*(u+v) := by field_simp
  rw [sub_mul,sub_mul,he]
  unfold drift
  nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (u-v)),
    mul_nonneg hd.le (sq_nonneg (u-v))]

/-- At fixed matching size the squared vacancy difference is no larger
in mean than the total number of vacancies in the two blocks. -/
theorem spread_upper (d k : ℕ) (a b : Fin q) :
    law d k (fun j => (vac d j a - vac d j b)^2) ≤
      law d k (fun j => vac d j a + vac d j b) := by
  by_cases hab : a = b
  · subst b
    apply law_mono
    intro j _ hj
    have := (feasible hj a).1
    simp
    linarith
  rw [← sub_nonpos, ← law_sub]
  refine le_trans ?_ (reversible d k hab (fun S => (divisor d S)⁻¹)).le
  exact law_mono fun j _ hj => drift_upper (feasible hj a).1 (feasible hj b).1
    (feasible hj a).2 (feasible hj b).2

/-- The lower bound detects the loss when a prescribed edge joins
different blocks. -/
theorem spread_lower {d : ℕ} (hd : 0 < d) (k : ℕ) {a b : Fin q} (hab : a ≠ b) :
    law d k (fun j => (vac d j a + vac d j b)/2 - vac d j a * vac d j b/d) ≤
      law d k (fun j => (vac d j a - vac d j b)^2) := by
  rw [← sub_nonneg, ← law_sub]
  refine le_trans (reversible d k hab (fun S => (d*S)⁻¹)).ge ?_
  exact law_mono fun j _ hj => drift_lower (by exact_mod_cast hd) (feasible hj a).1 (feasible hj b).1

#print axioms reversible
#print axioms spread_upper
#print axioms spread_lower
end KiwiLean.R552.Sparse
