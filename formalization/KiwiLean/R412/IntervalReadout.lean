import KiwiLean.R412.InteriorLock

/-!
# R412: sampled interval coordinates in the original metric graph

Choose one old name and parameter per source vertex, and one
representative per old diagram vertex. A near-edge sample far
from the two endpoint representatives is forced onto that open
edge for this very choice of coordinates.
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

structure Readout (H : Diagram V E) (O : Host Y E) (p : V → Y)
    (F : Interpolation G Y) (D : ℝ) where
  target : H.Intrinsic O p
  connected : G.Connected
  positive : 0 < D
  inverse : ∀ x y, gd G x y ≤ D * dist (F.send x) (F.send y)
  edge : X → E
  pos : X → ℝ
  onEdge : ∀ x, pos x ∈ Set.Icc 0 (O.length (edge x))
  image : ∀ x, F.send x = O.atPos (edge x) (pos x)
  rep : V → X
  near : ∀ u, dist (F.send (rep u)) (p u) ≤ 1

theorem readout (A : H.Intrinsic O p) (h : G.Connected) (hd : 0 < D)
    (hinv : ∀ x y, gd G x y ≤ D * dist (F.send x) (F.send y)) :
    Nonempty (H.Readout O p F D) := by
  choose e t ht he using fun x => O.cover (F.send x)
  choose z hz using fun u => Spread.sample F (p u)
  exact ⟨⟨A,h,hd,hinv,e,t,ht,he,z,hz⟩⟩

namespace Readout

variable (R : H.Readout O p F D)

def Remote (e : E) (x : X) (r : ℝ) :=
  ∀ u, H.src e = u ∨ H.dst e = u → r < gd G (R.rep u) x

theorem clear (h : R.Remote e x (2*D)) : Intrinsic.Distant H p e (F.send x) 1 := by
  intro u hu
  by_contra! h₁
  rw [dist_comm] at h₁
  have ht := (dist_triangle (F.send (R.rep u)) (p u) (F.send x)).trans (add_le_add (R.near u) h₁)
  exact (h u hu).not_ge ((R.inverse _ _).trans
    ((mul_le_mul_of_nonneg_left ht R.positive.le).trans (by linarith)))

theorem lock {s : ℝ} (hs : s ∈ Set.Icc 0 (O.length e))
    (h : R.Remote e x (2*D)) (hx : dist (F.send x) (O.atPos e s) ≤ 1) :
    R.edge x = e ∧ R.pos x ∈ Set.Ioo 0 (O.length e) ∧ |R.pos x-s| ≤ 1 := by
  have hh := R.clear h
  rw [R.image] at hh hx
  exact R.target.locked (R.onEdge x) hs hx hh

theorem step (hu : R.edge x = e) (hv : R.Remote e y (2*D)) (h : G.Adj x y) :
    R.edge y = e ∧ R.pos y ∈ Set.Ioo 0 (O.length e) ∧ |R.pos y-R.pos x| ≤ 1 := by
  subst e
  apply R.lock (R.onEdge _) hv
  rw [← R.image]
  exact F.edge h.symm

theorem inverse_pos (hxy : R.edge x = R.edge y) :
    gd G x y ≤ D*|R.pos x-R.pos y| := by
  refine (R.inverse _ _).trans ?_
  rw [R.image,R.image,hxy]
  apply mul_le_mul_of_nonneg_left _ R.positive.le
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq]
    using lipschitzWith_iff_dist_le_mul.mp (O.lip (R.edge y)) (R.pos x) (R.pos y)

include R in
theorem spread {s t : ℝ} (hx : dist (F.send x) (O.atPos e s) ≤ 1)
    (hy : dist (F.send y) (O.atPos e t) ≤ 1) (hst : s ≤ t) :
    gd G x y ≤ D*(2+t-s) := by
  have hu := lipschitzWith_iff_dist_le_mul.mp (O.lip e) s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)] at hu
  rw [dist_comm] at hy
  refine (R.inverse _ _).trans (mul_le_mul_of_nonneg_left ?_ R.positive.le)
  linarith [dist_triangle (F.send x) (O.atPos e s) (F.send y),
    dist_triangle (O.atPos e s) (O.atPos e t) (F.send y)]

end Readout
end Diagram
end KiwiLean.R412.Routing
