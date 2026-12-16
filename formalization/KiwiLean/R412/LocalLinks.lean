import KiwiLean.R412.IntervalJourney

/-!
# R412: the short-component dichotomy for interval journeys

A journey shorter than every excluded edge is either a same-edge
move or pays for both of its endpoint excursions to a single
component of the admitted edges. The composition proof permits
loops and zero payments at common endpoints.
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

namespace Diagram

def LocalLink (H : Diagram V E) (w : E → ℝ) (S : Finset E)
    (e : E) (s : ℝ) (f : E) (t d : ℝ) :=
  (e = f ∧ |s-t| ≤ d) ∨ ∃ u v a b, H.Tip w e a u ∧ H.Tip w f b v ∧
    H.Linked S u v ∧ |s-a| + |t-b| ≤ d

variable {H : Diagram V E} {w : E → ℝ} {S : Finset E} {e f g : E} {s t r a b d : ℝ}

theorem Tip.link {u v : V} (hu : H.Tip w e s u) (hv : H.Tip w e t v)
    (hb : |s-t| ≤ d) (hd : ∀ k ∉ S, d < w k) : H.Linked S u v := by
  by_cases he : e ∈ S
  · have go {x : V} {l : ℝ} (h : H.Tip w e l x) : H.Linked S (H.src e) x := by
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact .refl _
      exact .edge he
    exact (go hu).symm.trans (go hv)
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · linarith [(abs_le.mp hb).1,hd e he]
  · linarith [(abs_le.mp hb).2,hd e he]
  exact .refl _

namespace LocalLink

theorem mono (h : H.LocalLink w S e s f t a) (ha : a ≤ b) : H.LocalLink w S e s f t b := by
  rcases h with ⟨rfl,h⟩ | ⟨u,v,x,y,hx,hy,hc,hl⟩
  · exact .inl ⟨rfl,h.trans ha⟩
  exact .inr ⟨u,v,x,y,hx,hy,hc,hl.trans ha⟩

theorem join (hp : H.LocalLink w S e s f t a) (hq : H.LocalLink w S f t g r b)
    (hd : ∀ k ∉ S, a+b < w k) : H.LocalLink w S e s g r (a+b) := by
  rcases hp with ⟨rfl,h₁⟩ | ⟨u,v,x,y,hx,hy,hc,h₁⟩ <;>
    rcases hq with ⟨rfl,h₂⟩ | ⟨v',z,y',j,hy',hj,hc',h₂⟩
  · exact .inl ⟨rfl,(abs_sub_le _ t _).trans (add_le_add h₁ h₂)⟩
  · exact .inr ⟨v',z,y',j,hy',hj,hc',by linarith [abs_sub_le s t y']⟩
  · have ht := abs_sub_le r t y
    rw [abs_sub_comm r t] at ht
    exact .inr ⟨u,v,x,y,hx,hy,hc,by linarith⟩
  have ht := abs_sub_le y t y'
  rw [abs_sub_comm y t] at ht
  have hm := hy.link hy' (show |y-y'| ≤ a+b by
    linarith [abs_nonneg (s-x),abs_nonneg (r-j)]) hd
  exact .inr ⟨u,z,x,j,hx,hj,hc.trans (hm.trans hc'),by
    linarith [abs_nonneg (t-y),abs_nonneg (t-y')]⟩

theorem exit (h : H.LocalLink w S e s f t d) :
    min (min s (w e-s)) |s-t| ≤ d := by
  rcases h with ⟨_,h⟩ | ⟨_,_,u,v,hu,_,_,hl⟩
  · exact min_le_of_right_le h
  refine min_le_of_left_le ?_
  rcases hu with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact min_le_of_left_le (by linarith [le_abs_self (s-0),abs_nonneg (t-v)])
  exact min_le_of_right_le (by linarith [neg_le_abs (s-w e),abs_nonneg (t-v)])

end LocalLink

variable {P : E → ℝ → Y}

omit [MetricSpace Y] in
theorem Aligned.eq_link (A : H.Aligned w P) (hs : s ∈ Set.Icc 0 (w e))
    (ht : t ∈ Set.Icc 0 (w f)) (he : P e s = P f t) : H.LocalLink w S e s f t 0 := by
  rcases A e s hs f t ht he with ⟨rfl,rfl⟩ | ⟨u,h₁,h₂⟩
  · exact .inl ⟨rfl,by simp⟩
  exact .inr ⟨u,u,s,t,h₁,h₂,.refl _,by simp⟩

omit [MetricSpace Y] in
theorem Aligned.journey (A : H.Aligned w P)
    (hc : ∀ y, ∃ e, ∃ a ∈ Set.Icc 0 (w e), y = P e a)
    {x y : Y} (h : Journey w P x y d) (hd : ∀ k ∉ S, d < w k)
    (hs : s ∈ Set.Icc 0 (w e)) (ht : t ∈ Set.Icc 0 (w f)) (hx : x = P e s) (hy : y = P f t) :
    H.LocalLink w S e s f t d := by
  induction h generalizing e f s t with
  | stay =>
    exact A.eq_link hs ht (hx.symm.trans hy)
  | step g u v hu hv =>
    have h₀ : H.LocalLink w S g u g v |u-v| := .inl ⟨rfl,le_rfl⟩
    have h₁ := (A.eq_link (S := S) hs hu hx.symm).join h₀ (by simpa using hd)
    simpa only [zero_add,add_zero] using h₁.join (A.eq_link hv ht hy) (by simpa using hd)
  | @join x y z r l h₁ h₂ ih ih' =>
    obtain ⟨g,u,hu,he⟩ := hc y
    have hr (k : E) (hk : k ∉ S) : r < w k := by linarith [hd k hk,h₂.nn]
    have hl (k : E) (hk : k ∉ S) : l < w k := by linarith [hd k hk,h₁.nn]
    exact (ih hr hs hu hx he).join (ih' hl hu ht he hy) hd

theorem Intrinsic.nearby {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p)
    (hs : s ∈ Set.Icc 0 (O.length e)) (ht : t ∈ Set.Icc 0 (O.length f))
    (h : dist (O.atPos e s) (O.atPos f t) < d) (hd : ∀ k ∉ S, d ≤ O.length k) :
    H.LocalLink O.length S e s f t d := by
  obtain ⟨a,ha,h₁⟩ := A.approx _ _ _ h
  exact (A.aligned.journey O.cover h₁ (fun k hk => ha.trans_le (hd k hk))
    hs ht rfl rfl).mono ha.le

end Diagram
end KiwiLean.R412.Routing
