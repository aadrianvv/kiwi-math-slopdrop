import KiwiLean.R403Exchange
import Mathlib.Tactic.NoncommRing

/-!
# R403 Part II: defect balance without a Fredholm theorem

On a closed operator algebra, suppose an ideal has an additive cyclic
trace, and let "compact" mean the norm closure of that ideal. If T is
identity modulo compact operators, the two traceable defects 1−UT and
1−TU have equal trace. The proof replaces T by an invertible V modulo
the ideal, not just its closure. After multiplying by V⁻¹ one obtains
an elementary commutator with one traceable entry.

This abstract lemma neither assumes a kernel dimension formula nor
asserts that a particular crossed product comes with such an ideal.
-/

open Filter Set
open scoped Ring
noncomputable section
namespace KiwiLean.R403

/-- Only the restriction of `tr` to `fin` is used. It is not assumed to be
continuous, positive, or defined by any difference of infinite traces. -/
structure TracedIdeal (R : Type*) [NormedRing R] where
  alg : Subring R
  closed : IsClosed (alg : Set R)
  fin : AddSubgroup R
  incl : ∀ {x}, x ∈ fin → x ∈ alg
  left : ∀ {x y}, x ∈ alg → y ∈ fin → x * y ∈ fin
  right : ∀ {x y}, x ∈ fin → y ∈ alg → x * y ∈ fin
  tr : R → ℝ
  tr_sub : ∀ {x y}, x ∈ fin → y ∈ fin → tr (x - y) = tr x - tr y
  cyc : ∀ {x y}, x ∈ fin → y ∈ alg → tr (x * y) = tr (y * x)

namespace TracedIdeal
variable {R : Type*} [NormedRing R] (I : TracedIdeal R) {x y : R}

abbrev comp : AddSubgroup R := I.fin.topologicalClosure

lemma tr_add (hx : x ∈ I.fin) (hy : y ∈ I.fin) :
    I.tr (x + y) = I.tr x + I.tr y := by
  apply eq_add_of_sub_eq
  rw [← I.tr_sub (I.fin.add_mem hx hy) hy, add_sub_cancel_right]

lemma to_comp (hx : x ∈ I.fin) : x ∈ I.comp := I.fin.le_topologicalClosure hx

lemma comp_left (hx : x ∈ I.alg) (hy : y ∈ I.comp) : x * y ∈ I.comp := by
  have h : MapsTo (fun z ↦ x * z) (I.fin : Set R) I.fin := fun _ hz ↦ I.left hx hz
  exact h.closure (continuous_const.mul continuous_id) hy

lemma comp_right (hx : x ∈ I.comp) (hy : y ∈ I.alg) : x * y ∈ I.comp := by
  have h : MapsTo (fun z ↦ z * y) (I.fin : Set R) I.fin := fun _ hz ↦ I.right hz hy
  exact h.closure (continuous_id.mul continuous_const) hx

variable [CompleteSpace R]

lemma inverse_mem (hx : x ∈ I.alg) (h : ‖x‖ < 1) : (1 - x)⁻¹ʳ ∈ I.alg := by
  apply I.closed.mem_of_tendsto (hasSum_geom_series_inverse x h)
  exact Eventually.of_forall fun _ ↦ I.alg.sum_mem fun i _ ↦ I.alg.pow_mem hx i

/-- It suffices to control the individual monomials. No bound on their
trace norms, uniform in the degree, is needed. -/
lemma comp_resolvent {a b : R} (h : ‖x‖ < 1)
    (hp : ∀ n : ℕ, a * x ^ n * b ∈ I.comp) :
    a * (1 - x)⁻¹ʳ * b ∈ I.comp := by
  apply I.fin.isClosed_topologicalClosure.mem_of_tendsto
    (((hasSum_geom_series_inverse x h).mul_left a).mul_right b)
  exact Eventually.of_forall fun _ ↦ I.comp.sum_mem fun i _ ↦ hp i

/-- Both defects are traceable; there is no condition on their ranks.
In particular U need not be the adjoint, inverse, or generalized inverse. -/
theorem defect_balance {T U : R} (hT : T ∈ I.alg) (hU : U ∈ I.alg)
    (h : T - 1 ∈ I.comp)
    (hE : 1 - U * T ∈ I.fin) (hF : 1 - T * U ∈ I.fin) :
    I.tr (1 - U * T) = I.tr (1 - T * U) := by
  obtain ⟨d, hd, hn⟩ := Metric.mem_closure_iff.mp
    (show T - 1 ∈ closure (I.fin : Set R) from h) 1 one_pos
  rw [dist_eq_norm] at hn
  let V := T - d
  have hv : V ∈ I.alg := I.alg.sub_mem hT (I.incl hd)
  have hnorm : ‖1 - V‖ < 1 := by
    rw [norm_sub_rev, show V - 1 = T - 1 - d from sub_right_comm T d 1]
    exact hn
  have hu : IsUnit V := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm
  have hi : V⁻¹ʳ ∈ I.alg := by
    simpa only [sub_sub_cancel] using I.inverse_mem (I.alg.sub_mem I.alg.one_mem hv) hnorm
  have hl := Ring.inverse_mul_cancel _ hu
  have hr := Ring.mul_inverse_cancel _ hu
  let Z := V⁻¹ʳ * T - 1
  let Y := U * V
  have hz : Z ∈ I.fin := by
    have e : Z = V⁻¹ʳ * (T - V) := by rw [mul_sub, hl]
    rw [e, show T - V = d from sub_sub_cancel T d]
    exact I.left hi hd
  have hy : Y ∈ I.alg := I.alg.mul_mem hU hv
  have hf := I.right (I.left hi hF) hv
  have hf' : I.tr (V⁻¹ʳ * (1 - T * U) * V) = I.tr (1 - T * U) := by
    rw [I.cyc (I.left hi hF) hv, ← mul_assoc, hr, one_mul]
  have e : 1 - U * T - V⁻¹ʳ * (1 - T * U) * V = Z * Y - Y * Z := by
    have e' : U * V * (V⁻¹ʳ * T) = U * T := by rw [← mul_assoc, mul_assoc U V, hr, mul_one]
    dsimp only [Z, Y]
    rw [mul_sub (U * V), e', mul_sub V⁻¹ʳ, sub_mul, mul_one, hl]
    noncomm_ring
  exact sub_eq_zero.mp (by
    rw [← hf', ← I.tr_sub hE hf, e, I.tr_sub (I.right hz hy) (I.left hy hz),
      I.cyc hz hy, sub_self])

#print axioms defect_balance
end TracedIdeal
end KiwiLean.R403
