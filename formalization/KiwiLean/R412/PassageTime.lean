import KiwiLean.R412.FoldedStub
import KiwiLean.R412.IntervalJourney

/-!
# R412: the rescaled passage on each original interval

The scalar clock dilation lies in [1/(h+1),1]. Reparametrization
therefore preserves all coverage and endpoint conditions, and
has an inverse bound on each individual monotone track.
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

namespace Diagram.Passage

variable {H : Diagram V E} {O : Host Y E} {q : V → Y} {S : Finset E} {h : ℕ}
  {T : Host Z E} {p : V → Z} {e : E} (A : H.Intrinsic O q)
  (J : H.Passage O.length S h T p e)

def rate := J.time / O.length e

def evaluation (s : ℝ) := J.march.run (J.rate*s)

include A

theorem bounds : 1/((h:ℝ)+1) ≤ J.rate ∧ J.rate ≤ 1 := by
  have he := A.positive e
  constructor
  · rw [rate,le_div_iff₀ he,div_mul_eq_mul_div,one_mul]
    exact J.lower
  rw [rate,div_le_iff₀ he,one_mul]
  exact J.upper

theorem rate_pos : 0 < J.rate :=
  lt_of_lt_of_le (by positivity) (J.bounds A).1

theorem full : J.rate * O.length e = J.time :=
  div_mul_cancel₀ _ (A.positive e).ne'

theorem inside {s : ℝ} (hs : s ∈ Set.Icc 0 (O.length e)) : J.rate*s ∈ Set.Icc 0 J.time :=
  ⟨mul_nonneg (J.rate_pos A).le hs.1,
    (mul_le_mul_of_nonneg_left hs.2 (J.rate_pos A).le).trans_eq (J.full A)⟩

theorem lip {s t : ℝ} (hs : s ∈ Set.Icc 0 (O.length e)) (ht : t ∈ Set.Icc 0 (O.length e)) :
    dist (J.evaluation s) (J.evaluation t) ≤ |s-t| := by
  refine (J.march.lip _ (J.inside A hs) _ (J.inside A ht)).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (J.rate_pos A)]
  exact mul_le_of_le_one_left (abs_nonneg _) (J.bounds A).2

theorem tip {s : ℝ} {u : V} (hu : H.Tip O.length e s u) : J.evaluation s = p u := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [evaluation,mul_zero,J.march.start]
  rw [evaluation,J.full A,J.march.finish]

theorem reaches {u : ℝ} (hu : u ∈ Set.Icc 0 (T.length e)) :
    ∃ s ∈ Set.Icc 0 (O.length e), J.evaluation s = T.atPos e u := by
  obtain ⟨v,hv,hv'⟩ := J.onto u hu
  have hr := J.rate_pos A
  refine ⟨v/J.rate,⟨div_nonneg hv.1 hr.le,(div_le_iff₀ hr).mpr ?_⟩,?_⟩
  · rw [mul_comm,J.full A]; exact hv.2
  rw [evaluation,mul_div_cancel₀ _ hr.ne',hv']

theorem inverse (s t : ℝ) (i : E × Bool) :
    |s-t| ≤ ((h:ℝ)+1) *
      |J.march.coord i (J.rate*s) - J.march.coord i (J.rate*t)| := by
  rw [J.march.speed,← mul_sub,abs_mul,abs_of_pos (J.rate_pos A),← mul_assoc]
  have h₀ : 0 < (h:ℝ)+1 := by positivity
  have h₁ := (div_le_iff₀ h₀).mp (J.bounds A).1
  rw [mul_comm] at h₁
  exact le_mul_of_one_le_left (abs_nonneg _) h₁

theorem sample {s : ℝ} (hs : s ∈ Set.Icc 0 (O.length e)) :
    ∃ i ∈ J.march.pieces, J.march.coord i (J.rate*s) ∈ Set.Icc 0 (T.length i.1) ∧
      J.evaluation s = T.atPos i.1 (J.march.coord i (J.rate*s)) :=
  J.march.cover ((div_pos (A.positive e) (by positivity)).trans_le J.lower) _
    (J.inside A hs)

theorem direct {s : ℝ} (he : e ∉ S) {i : E × Bool} (hi : i ∈ J.march.pieces) :
    i.1 = e ∧ J.march.coord i (J.rate*s) = s/((h:ℝ)+1) := by
  obtain ⟨ht,hc⟩ := J.straight he
  refine ⟨(J.localize i hi).resolve_right (fun k => he k.1),?_⟩
  rw [hc,rate,ht]
  have := A.positive e
  field_simp

end Diagram.Passage
end KiwiLean.R412.Routing
