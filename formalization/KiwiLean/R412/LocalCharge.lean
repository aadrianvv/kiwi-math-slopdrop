import KiwiLean.R412.RadialScore
import KiwiLean.R412.ClippedGap
import KiwiLean.R412.StarContinuity

/-!
# R412 §§6–8: charging a coarse discrepancy on a single output course

For the inverse estimate in routing both points are assigned to the
same edge, so no shortest-path classification on a cyclic graph is
needed. The two possible charges are a common-star/common-edge
comparison (9), or the endpoint comparison (10) on a competing edge.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

namespace Coarse

/-- All profiles are in an ordered sum p ≤ q. The numerical charge is
for the actual output position difference, not for lifted noises. -/
def Charge (D A T g jump : ℝ) : Prop :=
  ∃ r s m p q, 0 ≤ r ∧ r ≤ s ∧ s ≤ m ∧ p ≤ q ∧ g = s-r ∧
    (A/2)*(score D m s T q - score D m r T p) ≤ jump

def jumpScale (b A T : ℝ) := 10*b^2*A*T

def allowance (b D : ℝ) := 10000*b^2*D

theorem Charge.remote {D A T g b jump : ℝ} (h : Charge D A T g jump)
    (hD : 0 < D) (hA : 0 < A) (hT : 0 < T) (hb : 1 ≤ b) (hg : allowance b D ≤ g) :
    100 * jumpScale b A T < jump := by
  obtain ⟨r,s,m,p,q,hr,hrs,hm,hpq,rfl,hh⟩ := h
  have he : 10000*b^2 ≤ (s-r)/D := (le_div_iff₀ hD).mpr hg
  have hl := score_rise hD hT.le hr hrs hm hpq
  have hc : 2000*b^2 < (s-r)/D-20 := by nlinarith
  have hp := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hc hT) (half_pos hA)
  unfold jumpScale
  linarith [mul_le_mul_of_nonneg_left hl (half_pos hA).le]

end Coarse

namespace SplitTree
open Coarse

variable {V E J : Type*} (T : SplitTree V E) [Fintype E] {e f : E}

theorem projection_other (hne : f ≠ e) (w : ℝ) :
    T.project e (T.onEdge f w) =
      if T.side e (T.u f) then T.cost e else 0 := by
  unfold project
  rw [T.shift_other_edge hne]
  split <;> ring

theorem projection_same_course (e f : E) (x y : ℝ) :
    T.project e (T.onEdge f y) - T.project e (T.onEdge f x) ≤ |y-x| := by
  by_cases h : f = e
  · subst f
    rw [T.project_onEdge,T.project_onEdge]
    exact le_abs_self _
  rw [T.projection_other h,T.projection_other h,sub_self]
  exact abs_nonneg _

variable [Fintype J] {o : V} {leaf : J → V} {x y u v : E → ℝ}
    {A L k r s m D M p q a b t x₀ y₀ : ℝ}

/-- The noisy ordered pair and two endpoint comparisons deliver the
charge, including when the assigned course differs from the tested edge. -/
theorem course_charge (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L) (hA : 2*(2*k+1)*L ≤ A)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hm : s ≤ m) (hp : p ≤ q)
    (hsa : a = score D m r M p) (hsb : b = score D m s M q)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ t) (hd : A*t ≤ T.cost e)
    (hu : T.raw leaf u e 0) (hv : T.raw leaf v e (A*t))
    (hx : T.point o leaf x (T.onEdge f x₀)) (hy : T.point o leaf y (T.onEdge f y₀))
    (huy : T.compares e u y A L b) (hxv : T.compares e x v A L (t-a))
    (hxy : T.compares e x y A L (b-a)) :
    Charge D A M (s-r) |y₀-x₀| := by
  refine ⟨r,s,m,p,q,hr,hrs,hm,hp,rfl,?_⟩
  rw [← hsa,← hsb]
  exact (T.project_gap ho hl hk hL hA ha hab ht hd hu hv hx hy huy hxv hxy).trans
    (T.projection_same_course e f x₀ y₀)

/-- For the competing branch only one point need be represented in
this star. Its projected position vanishes on the measured edge. -/
theorem competitor_charge (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L) (hA : 2*(2*k+1)*L ≤ A)
    (hne : f ≠ e) (hside : T.side e (T.u f) = false)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hm : s ≤ m) (hflat : r/D ≤ 10) (hp : 0 ≤ q)
    (hsb : b = score D m s M q) (hd : (A/2)*b ≤ T.cost e) (hu : T.raw leaf u e 0)
    (hy : T.point o leaf y (T.onEdge f y₀)) (h : T.compares e u y A L b) (x₀ : ℝ) :
    Charge D A M (s-r) |y₀-x₀| := by
  refine ⟨r,s,m,0,q,hr,hrs,hm,hp,rfl,?_⟩
  have hh := T.project_rise ho hl hk hL hA hd hu hy h
  rw [T.projection_other hne,hside] at hh
  have hz : score D m r M 0 = 0 := by simp [score,radial_flat D m hflat]
  rw [← hsb,hz,sub_zero]
  exact le_trans hh (abs_nonneg _)

end SplitTree
end KiwiLean.R412
