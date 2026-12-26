import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Function Set
noncomputable section

/-- The actual lift of an injective circle map is injective on the real line
if its period increment is ±1. The proof uses the literal quotient fibers,
not an assumed orientation or an absence of critical points. -/
theorem real_lift_orientation {u : ℝ→ℝ} {f : AddCircle (1:ℝ)→AddCircle 1}
    (hc : Continuous u) (hf : Injective f)
    (hproj : ∀ t : ℝ, (u t : AddCircle (1:ℝ))=f t)
    (hper : (∀ t, u (t+1)=u t+1) ∨ ∀ t, u (t+1)=u t-1) :
    (StrictMono u ∧ u 1=u 0+1) ∨ (StrictAnti u ∧ u 1=u 0-1) := by
  have hI : Injective u := by
    intro a b hab
    have H : (a:AddCircle (1:ℝ))=b := hf (by rw [← hproj a,← hproj b,hab])
    have hz : ((a-b:ℝ):AddCircle (1:ℝ))=0 := by rw [AddCircle.coe_sub,H,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    have hk' : (k:ℝ)=a-b := by simpa only [zsmul_eq_mul,mul_one] using hk
    have E : a=b+(k:ℝ) := by linarith
    rcases hper with P|P
    · have hP : Periodic (fun t:ℝ => u t-t) 1 := by
        intro t
        change u (t+1)-(t+1)=u t-t
        rw [P]
        ring
      have D := hP.int_mul k b
      simp only [mul_one] at D
      change u (b+(k:ℝ))-(b+(k:ℝ))=u b-b at D
      rw [← E,hab] at D
      linarith
    · have hP : Periodic (fun t:ℝ=>u t+t) 1 := by
        intro t
        change u (t+1)+(t+1)=u t+t
        rw [P]
        ring
      have D := hP.int_mul k b
      simp only [mul_one] at D
      change u (b+(k:ℝ))+(b+(k:ℝ))=u b+b at D
      rw [← E,hab] at D
      linarith
  rcases hc.strictMono_of_inj hI with hm|hm
  · left
    refine ⟨hm,?_⟩
    rcases hper with P|P
    · simpa only [zero_add] using P 0
    · have H := hm (show (0:ℝ)<1 from zero_lt_one)
      have D := P 0
      rw [zero_add] at D
      linarith
  · right
    refine ⟨hm,?_⟩
    rcases hper with P|P
    · have H := hm (show (0:ℝ)<1 from zero_lt_one)
      have D := P 0
      rw [zero_add] at D
      linarith
    · simpa only [zero_add] using P 0

/-- The sign hypothesis in the cone-length substitution is forced by the
original circle's degree-one homeomorphism, even if the analytic lift has
critical derivative zeros. -/
theorem real_lift_derivative_orientation {u du : ℝ→ℝ} {f : AddCircle (1:ℝ)→AddCircle 1}
    (hc : Continuous u) (hf : Injective f)
    (hproj : ∀ t : ℝ, (u t : AddCircle (1:ℝ))=f t)
    (hper : (∀ t, u (t+1)=u t+1) ∨ ∀ t, u (t+1)=u t-1)
    (hd : ∀ t∈Ioo (0:ℝ) 1, HasDerivAt u (du t) t) :
    (u 1=u 0+1 ∧ ∀ t∈Ioo (0:ℝ) 1,0≤du t) ∨
    (u 1=u 0-1 ∧ ∀ t∈Ioo (0:ℝ) 1,du t≤0) := by
  rcases real_lift_orientation hc hf hproj hper with ⟨h,E⟩|⟨h,E⟩
  · exact Or.inl ⟨E, fun t ht => (hd t ht).nonneg_of_monotone h.monotone⟩
  · exact Or.inr ⟨E, fun t ht => (hd t ht).nonpos_of_antitone h.antitone⟩

#print axioms real_lift_orientation
#print axioms real_lift_derivative_orientation
end
end KiwiLean.R405
