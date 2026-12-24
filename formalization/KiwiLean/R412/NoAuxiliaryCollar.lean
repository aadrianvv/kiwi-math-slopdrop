import KiwiLean.R412.ScaledMarks

/-!
# R412: the short components avoid every true collar

The original long edge is forced throughout a large graph ball.
A point of its interior, far from the two ends, cannot be within
one of a different edge or a vertex, since the endpoints would
be too far away even from that nearby point.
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

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

namespace Readout.Marks

variable {R : H.Readout O p F D} {J : ℝ} (M : R.Marks e J)

theorem no_other (k : Fin 5) (hx : gd G (M.mark k) x ≤ 500*J)
    {f : E} {s : ℝ} (hs : s ∈ Set.Icc 0 (O.length f))
    (hf : dist (F.send x) (O.atPos f s) ≤ 1) :
    f = e ∧ s ∈ Set.Ioo 0 (O.length e) := by
  have he := M.open_ball k hx
  have ha := R.distant_neighbor (M.remote k) hx
  have hp : Intrinsic.Distant H p e (O.atPos f s) 1 := by
    intro u hu
    by_contra! h
    have hh := dist_triangle (F.send x) (O.atPos f s) (p u)
    have ht := dist_triangle (F.send x) (p u) (F.send (R.rep u))
    rw [dist_comm (p u) (F.send (R.rep u))] at ht
    have hl : dist (F.send x) (F.send (R.rep u)) ≤ 3 := by linarith [R.near u]
    have hg := (R.inverse _ _).trans (mul_le_mul_of_nonneg_left hl R.positive.le)
    rw [gd_sym] at hg
    linarith [ha u hu,M.large,R.positive]
  have hi := R.onEdge x
  rw [dist_comm,R.image,he] at hf
  rw [he] at hi
  have ht := R.target.locked hs hi hf hp
  exact ⟨ht.1,ht.2.1⟩

theorem avoid [Fintype E] {S : Finset E} (hc : H.Whole) (he : e ∉ S)
    (k : Fin 5) {v : V} (hx : Spread.Touches H O p F S v x) :
    500*J < gd G (M.mark k) x := by
  by_contra! hh
  rcases hx with hx|⟨f,hf,_,s,hs,hx⟩
  · have : Nonempty E := ⟨e⟩
    obtain ⟨a,ha|ha⟩ := hc.incident v
    · rw [← ha,← R.target.start] at hx
      have h := (M.no_other k hh ⟨le_rfl,R.target.nn a⟩ hx).2.1
      exact lt_irrefl _ h
    rw [← ha,← R.target.finish] at hx
    obtain ⟨rfl,h⟩ := M.no_other k hh ⟨R.target.nn a,le_rfl⟩ hx
    exact lt_irrefl _ h.2
  exact he ((M.no_other k hh hs hx).1 ▸ hf)

end Readout.Marks
end Diagram
end KiwiLean.R412.Routing
