import KiwiLean.R412.CutCross

/-!
# R412: the unit bound by the middle point

If an increasing edge projection spans [u,v], the curve
visits its midpoint. From there, either walking back to u
or first leaving that physical edge costs at least half the
span. The same applies to the remaining half. Thus the
projection has size at most one, without a tree-metric or
global noncontraction assumption on the chart.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

namespace Intrinsic

variable [Fintype E] (B : H.Intrinsic O p) (h : H.Forest A) (he : e ∈ A)
  {T : Set Y} {G : SimpleGraph X} (F : Interpolation G Y) {x y : X}

include B h he

theorem read_dist (ha : a ∈ sheetSet O A) {m d : ℝ} (hd : 0 ≤ d)
    (hl : d ≤ m) (hr : m+d ≤ O.length e)
    (hs : d ≤ |m - H.reading O A e a|) : d ≤ dist (O.atPos e m) a := by
  obtain ⟨f,hf,t,ht,rfl⟩ := ha
  have hm : m ∈ Set.Icc 0 (O.length e) := ⟨hd.trans hl,by linarith⟩
  by_contra! hh
  obtain ⟨d',hd',hj⟩ := B.approx _ _ _ hh
  rcases B.aligned.journey O.cover hj (S := univ)
      (fun g hg => (hg (mem_univ g)).elim) hm ht rfl rfl with
    ⟨rfl,hh'⟩|⟨u,v,b,c,hu,_,_,hp⟩
  · rw [B.read_at h he hf ht,rod,ite_eq_left rfl] at hs
    linarith
  rcases hu with ⟨rfl,_⟩|⟨rfl,_⟩
  · linarith [le_abs_self (m-0),abs_nonneg (t-c)]
  linarith [neg_le_abs (m-O.length e),abs_nonneg (t-c)]

theorem increasing (hxy : G.Adj x y) (ha : F.arc x y ⊆ sheetSet O A)
    (hd : H.reading O A e (F.send x) < H.reading O A e (F.send y)) :
    H.reading O A e (F.send y) - H.reading O A e (F.send x) ≤ 1 := by
  let a := H.reading O A e (F.send x)
  let b := H.reading O A e (F.send y)
  let m := (a+b)/2
  let d := (b-a)/2
  have hx := ha (F.arc_start x y)
  have hy := ha (F.arc_end hxy)
  have hn : 0 ≤ a := (B.read_range h he hx).1
  have hu : b ≤ O.length e := (B.read_range h he hy).2
  change a < b at hd
  have hp : 0 ≤ d := by unfold d; linarith
  have hl : d ≤ m := by unfold d m; linarith
  have hr : m+d ≤ O.length e := by unfold d m; linarith
  have hx' := B.read_dist h he hx hp hl hr ((show d ≤ m-a by unfold d m; linarith).trans
    (le_abs_self (m-a)))
  have hy' := B.read_dist h he hy hp hl hr ((show d ≤ -(m-b) by unfold d m; linarith).trans
    (neg_le_abs (m-b)))
  obtain ⟨t,ht,heq⟩ := B.arc_crosses h he F hxy ha hd m
    (show m ∈ Set.Icc a b by unfold m; constructor <;> linarith)
  rw [← heq,← F.start x y] at hx'
  rw [← heq,← F.finish x y hxy] at hy'
  have hx₀ := hx'.trans (lipschitzWith_iff_dist_le_mul.mp (F.speed x y) t 0)
  have hy₀ := hy'.trans (lipschitzWith_iff_dist_le_mul.mp (F.speed x y) t 1)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hx₀
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hy₀
  change b-a ≤ 1
  unfold d at hx₀ hy₀
  linarith

end Intrinsic
end Diagram
end KiwiLean.R412.Routing
