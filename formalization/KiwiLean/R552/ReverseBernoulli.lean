import KiwiLean.R552.MatchingReversedFactors
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Vacancy polynomials at unit argument are Bernoulli products

Include probability one when a zero occurs at the origin. No
perfect-matching existence assumption on the graph is needed.
-/

set_option autoImplicit false
noncomputable section
open Polynomial
namespace KiwiLean.R552.Window

def trial (p : ℝ) : ℝ[X] := C (1-p) + C p * X
def law (s : Multiset ℝ) := (s.map trial).prod
def Valid (s : Multiset ℝ) : Prop := ∀ p ∈ s, 0 ≤ p ∧ p ≤ 1

def center (s : Multiset ℝ) : ℝ := s.sum
def curvature (s : Multiset ℝ) : ℝ := (s.map (fun p => p^2)).sum

variable {s : Multiset ℝ} {p : ℝ}

lemma Valid.head (h : Valid (p ::ₘ s)) : 0 ≤ p ∧ p ≤ 1 := h _ (Multiset.mem_cons_self _ _)
lemma Valid.tail (h : Valid (p ::ₘ s)) : Valid s :=
  fun _ hp => h _ (Multiset.mem_cons_of_mem hp)

@[simp] lemma law_cons : law (p ::ₘ s) = trial p * law s := by simp [law]
@[simp] lemma center_cons : center (p ::ₘ s) = p + center s := by simp [center]
@[simp] lemma curvature_cons : curvature (p ::ₘ s) = p^2 + curvature s := by simp [curvature]

lemma center_nonneg (h : Valid s) : 0 ≤ center s := by
  induction s using Multiset.induction_on with
  | empty => simp [center]
  | cons p s ih =>
    rw [center_cons]
    exact add_nonneg h.head.1 (ih h.tail)

lemma curvature_nonneg (s : Multiset ℝ) : 0 ≤ curvature s := by
  induction s using Multiset.induction_on with
  | empty => simp [curvature]
  | cons p s ih =>
    rw [curvature_cons]
    exact add_nonneg (sq_nonneg _) ih

lemma law_one (s : Multiset ℝ) : (law s).eval 1 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [law]
  | cons p s ih => simp [trial,ih]

lemma shifted_factor {r : ℝ} (hr : 0 ≤ r) :
    X + C r = C (1+r) * trial ((1+r)⁻¹) := by
  have hh : (1+r) * (1-(1+r)⁻¹) = r := by
    rw [mul_sub,mul_one,mul_inv_cancel₀ (by positivity)]
    ring
  rw [trial,mul_add,← mul_assoc,← C_mul,← C_mul,hh,mul_inv_cancel₀ (by positivity),
    C_1,one_mul,add_comm]

lemma law_of_shifted_roots {ρ : Multiset ℝ} (hr : ∀ r ∈ ρ, 0 ≤ r) :
    ∃ (s : Multiset ℝ) (c : ℝ), Valid s ∧ 0 < c ∧
      (ρ.map (fun r => X+C r)).prod = C c * law s := by
  induction ρ using Multiset.induction_on with
  | empty => exact ⟨0,1,fun p h => by simp at h,by norm_num,by simp [law]⟩
  | cons r ρ ih =>
    obtain ⟨s,c,hs,hc,he⟩ := ih (fun a ha => hr a (Multiset.mem_cons_of_mem ha))
    have hh := hr _ (Multiset.mem_cons_self _ _)
    refine ⟨(1+r)⁻¹ ::ₘ s,(1+r)*c,?_,by positivity,?_⟩
    · intro p hp
      rcases Multiset.mem_cons.mp hp with rfl | h
      · exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
      · exact hs p h
    · rw [Multiset.map_cons,Multiset.prod_cons,shifted_factor hh,he,law_cons,map_mul]
      ring

theorem reversed_law {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {M : ℕ} {N : ℝ} (hm : 0 < M) (hn : Fintype.card V ≤ 2*M) (hN : 0 < N) :
    ∃ s : Multiset ℝ, Valid s ∧
      let R := reversedScaled (realMatchingPolynomial G) M N
      0 < R.eval 1 ∧ R = C (R.eval 1) * law s := by
  obtain ⟨ρ,b,_,hρ,hb,hR⟩ := reversedMatching_factors G hm hn hN
  obtain ⟨s,c,hs,hc,he⟩ := law_of_shifted_roots hρ
  rw [he,← mul_assoc,← C_mul] at hR
  refine ⟨s,hs,?_⟩
  rw [hR]
  simp only [eval_mul,eval_C,law_one,mul_one]
  exact ⟨mul_pos hb hc,True.intro⟩

#print axioms reversed_law
end KiwiLean.R552.Window
