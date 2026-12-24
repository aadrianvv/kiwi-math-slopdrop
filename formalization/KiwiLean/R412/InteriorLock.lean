import KiwiLean.R412.IntervalJourney

/-!
# R412: the direct coordinate when both exits are too far

If a point sees a specified edge at distance at most r, but
neither endpoint is that close, every valid description of the
point is in the open edge at coordinate distance at most r.
No shortest-path or preferred parametrization is required.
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

namespace Diagram.Intrinsic

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f : E}
  {x y : Y} {s t a r : ℝ} (A : H.Intrinsic O p)

def Distant (H : Diagram V E) (p : V → Y) (e : E) (x : Y) (a : ℝ) :=
  ∀ u, H.src e = u ∨ H.dst e = u → a < dist x (p u)

theorem travel (h : Journey O.length O.atPos x y a) : dist x y ≤ a := by
  refine h.maps id ?_
  intro g u _ v _
  simpa only [id_eq,NNReal.coe_one,one_mul,Real.dist_eq]
    using lipschitzWith_iff_dist_le_mul.mp (O.lip g) u v

include A

theorem lock (h : Journey O.length O.atPos x y a)
    (hy : y = O.atPos e s) (hs : s ∈ Set.Icc 0 (O.length e))
    (hf : Distant H p e x a) :
    ∃ b ∈ Set.Icc 0 (O.length e), x = O.atPos e b ∧ |b-s| ≤ a := by
  induction h generalizing s with
  | stay => exact ⟨_,hs,hy,by simp⟩
  | step g u v hu hv =>
    rcases A.aligned _ _ hv _ _ hs hy with ⟨rfl,rfl⟩|⟨k,ha,hb⟩
    · exact ⟨_,hu,rfl,le_rfl⟩
    have hh := hf k (hb.imp And.right And.right)
    rw [← A.at_tip ha] at hh
    exact (hh.not_ge (travel (.step g _ _ hu hv))).elim
  | @join x y z d k h₁ h₂ ih ih' =>
    have hy' : Distant H p e y k := by
      intro u hu
      linarith [hf u hu,travel h₁,dist_triangle x y (p u)]
    obtain ⟨b,hb,hb',hs'⟩ := ih' hy hs hy'
    have hx' : Distant H p e x d := by
      intro u hu
      linarith [hf u hu,h₂.nn]
    obtain ⟨c,hc,hc',ht⟩ := ih hb' hb hx'
    exact ⟨c,hc,hc',(abs_sub_le _ b _).trans (add_le_add ht hs')⟩

theorem locked (ht : t ∈ Set.Icc 0 (O.length f)) (hs : s ∈ Set.Icc 0 (O.length e))
    (hd : dist (O.atPos f t) (O.atPos e s) ≤ r)
    (hf : Distant H p e (O.atPos f t) r) :
    f = e ∧ t ∈ Set.Ioo 0 (O.length e) ∧ |t-s| ≤ r := by
  have go (k : ℝ) (hk : r < k) : f = e ∧ |t-s| < k := by
    have hl := hf _ (.inl rfl)
    have hr := hf _ (.inr rfl)
    obtain ⟨a,ha,hj⟩ := A.approx _ _ _ (hd.trans_lt (lt_min hk (lt_min hl hr)))
    obtain ⟨ha',he⟩ := lt_min_iff.mp ha
    have hp : Distant H p e (O.atPos f t) a := by
      rintro u (rfl|rfl)
      · exact (lt_min_iff.mp he).1
      exact (lt_min_iff.mp he).2
    obtain ⟨b,hb,hh,hc⟩ := A.lock hj rfl hs hp
    rcases A.aligned _ _ ht _ _ hb hh with ⟨rfl,rfl⟩|⟨u,h₁,h₂⟩
    · exact ⟨rfl,hc.trans_lt ha'⟩
    have hh' := hf u (h₂.imp And.right And.right)
    rw [← A.at_tip h₁,dist_self] at hh'
    exact ((dist_nonneg.trans hd).not_gt hh').elim
  have hfe := (go (r+1) (by linarith)).1
  subst f
  refine ⟨rfl,⟨?_,?_⟩,?_⟩
  · refine ht.1.lt_of_ne (fun he => ?_)
    have hl := hf _ (.inl rfl)
    rw [← he,A.start,dist_self] at hl
    exact (dist_nonneg.trans hd).not_gt hl
  · refine ht.2.lt_of_ne (fun he => ?_)
    have hr := hf _ (.inr rfl)
    rw [he,A.finish,dist_self] at hr
    exact (dist_nonneg.trans hd).not_gt hr
  by_contra! h
  exact lt_irrefl _ (go _ h).2

end Diagram.Intrinsic
end KiwiLean.R412.Routing
