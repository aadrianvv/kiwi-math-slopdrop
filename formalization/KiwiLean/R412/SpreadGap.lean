import KiwiLean.R412.Subdivision
import KiwiLean.R412.ArcCover

/-!
# R412: the spread gap on the original metric graph

Choose among h+1 levels by counting the transition level of
each edge. The witness sets consist of the actual graph vertices
within one of the corresponding closed host edge. The inverse
inequality forces every selected long edge to have large length.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Spread

variable {E X Y : Type*} {D F : ℝ} {h : ℕ}

theorem gap [Fintype E] (A : E → ℕ → Prop) (ha : ∀ e, Monotone (A e))
    (hc : Fintype.card E ≤ h) :
    ∃ i ≤ h, ∀ e, A e i ∨ ¬A e (i+1) := by
  by_contra! hne
  choose e he using fun i : Fin (h+1) => hne i.val (Nat.le_of_lt_succ i.isLt)
  have he' : Function.Injective e := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · have htt := ha (e i) (show i.val+1 ≤ j.val from h) (he i).2
      rw [hij] at htt
      exact ((he j).1 htt).elim
    · exact h
    have htt := ha (e j) (show j.val+1 ≤ i.val from h) (he j).2
    rw [← hij] at htt
    exact ((he i).1 htt).elim
  have hh := (Fintype.card_le_of_injective e he').trans hc
  rw [Fintype.card_fin] at hh
  omega

variable {G : SimpleGraph X} {A : E → Set X}

def small (G : SimpleGraph X) (A : E → Set X) (r : ℝ) (e : E) :=
  ∀ x ∈ A e, ∀ z ∈ A e, gd G x z ≤ r

theorem separate [Fintype E] (G : SimpleGraph X) (A : E → Set X)
    (hc : Fintype.card E ≤ h) (hd : 0 ≤ D) (hf : 1 ≤ F) :
    ∃ i ≤ h, ∃ S : Finset E,
      (∀ e ∈ S, small G A (F^i*D) e) ∧
      ∀ e ∉ S, ∃ x ∈ A e, ∃ z ∈ A e, F*(F^i*D) < gd G x z := by
  have ha (e : E) : Monotone (fun i : ℕ => small G A (F^i*D) e) := by
    intro i j hij hx x h y hy
    exact (hx x h y hy).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf hij) hd)
  obtain ⟨i,hi,hg⟩ := gap (fun e i => small G A (F^i*D) e) ha hc
  refine ⟨i,hi,univ.filter (small G A (F^i*D)),fun e he => (mem_filter.mp he).2,?_⟩
  intro e he
  have hn := (hg e).resolve_left (fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))
  unfold small at hn
  push Not at hn
  rw [pow_succ',mul_assoc] at hn
  exact hn

variable [MetricSpace Y] (T : Host Y E) (f : X → Y)

def cloud (e : E) : Set X :=
  {x | ∃ t ∈ Set.Icc 0 (T.length e), dist (f x) (T.atPos e t) ≤ 1}

theorem span {e : E} {x y : X} (hx : x ∈ cloud T f e) (hy : y ∈ cloud T f e) :
    dist (f x) (f y) ≤ T.length e+2 := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  have h := lipschitzWith_iff_dist_le_mul.mp (T.lip e) s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
  have hu : |s-t| ≤ T.length e := abs_le.mpr
    ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  rw [dist_comm] at hy
  linarith [dist_triangle (f x) (T.atPos e s) (f y),
    dist_triangle (T.atPos e s) (T.atPos e t) (f y)]

theorem short_long [Fintype E] (hc : Fintype.card E ≤ h) (hd : 0 < D)
    (hf : 1 ≤ F) (hinv : ∀ x z, gd G x z ≤ D*dist (f x) (f z)) :
    ∃ i ≤ h, ∃ S : Finset E,
      (∀ e ∈ S, small G (cloud T f) (F^i*D) e) ∧
      ∀ e ∉ S, F*F^i-2 < T.length e ∧
        ∃ x ∈ cloud T f e, ∃ z ∈ cloud T f e, F*(F^i*D) < gd G x z := by
  obtain ⟨i,hi,S,hs,hl⟩ := separate G (cloud T f) hc hd.le hf
  refine ⟨i,hi,S,hs,fun e he => ?_⟩
  obtain ⟨x,hx,z,hz,hxz⟩ := hl e he
  refine ⟨?_,x,hx,z,hz,hxz⟩
  have hu := (hinv x z).trans (mul_le_mul_of_nonneg_left (span T f hx hz) hd.le)
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith

end Spread
end KiwiLean.R412.Routing
