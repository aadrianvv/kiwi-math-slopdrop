import KiwiLean.R398.CardyMidpoints

/-!
# Bracketing the literal vertex crossing

An inward and an outward set of four boundary midpoints suffice.
No uniform lower bound on boundary-edge length is used. Each shift
is at most five times the chart mesh, even in a fjord.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site} {D : Pointed V} {z : Triple} {r : ℝ}

structure Shifted (D : Pointed V) (z : Triple) (r : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ma : Mid D a
  mb : Mid D b
  mc : Mid D c
  md : Mid D d
  ha : |a-0| ≤ 5*r
  hb : |b-z 0| ≤ 5*r
  hc : |c-z 1| ≤ 5*r
  hd : |d-z 2| ≤ 5*r

namespace Shifted

variable (q : Shifted D z r)

def offsets : Triple := ![q.b-q.a,q.c-q.a,q.d-q.a]

theorem marks : MidMarks (D.repoint q.a) q.offsets := by
  refine ⟨shift_mid (by rw [add_zero];exact q.ma),?_⟩
  intro i
  apply shift_mid
  fin_cases i
  · change Mid D (q.a+(q.b-q.a));rw [add_sub_cancel];exact q.mb
  · change Mid D (q.a+(q.c-q.a));rw [add_sub_cancel];exact q.mc
  · change Mid D (q.a+(q.d-q.a));rw [add_sub_cancel];exact q.md

theorem near (pos : 0 < r) : ‖q.offsets - z‖ ≤ 10*r := by
  have cmp {x y : ℝ} (h : |x-y| ≤ 5*r) : ‖x-q.a-y‖ ≤ 10*r := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
      (abs_le.mp q.ha).1,(abs_le.mp q.ha).2]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 10*r)).mpr
  intro i
  fin_cases i
  · exact cmp q.hb
  · exact cmp q.hc
  · exact cmp q.hd

theorem source (dom : Domain V) :
    (midQuad (D.repoint q.a) dom q.offsets).source = tilesOn D (Icc q.a q.b) := by
  change tilesOn (D.repoint q.a) (Icc 0 (q.b-q.a)) = _
  simpa only [sub_self] using shift_tiles D q.a q.a q.b

theorem target (dom : Domain V) :
    (midQuad (D.repoint q.a) dom q.offsets).target = tilesOn D (Icc q.c q.d) :=
  shift_tiles D q.a q.c q.d

end Shifted

theorem bracket (dom : Domain V) (mesh : D.Mesh r) (pos : 0 < r) (w : Wide z) :
    (∃ q : Shifted D z r, (midQuad (D.repoint q.a) dom q.offsets).prob ≤ (D.quad dom z).prob) ∧
    (∃ q : Shifted D z r, (D.quad dom z).prob ≤ (midQuad (D.repoint q.a) dom q.offsets).prob) := by
  obtain ⟨⟨a,ma,al,ha⟩,⟨a',ma',ah,ha'⟩⟩ := split_mid mesh pos 0
  obtain ⟨⟨b,mb,bl,hb⟩,⟨b',mb',bh,hb'⟩⟩ := split_mid mesh pos (z 0)
  obtain ⟨⟨c,mc,cl,hc⟩,⟨c',mc',ch,hc'⟩⟩ := split_mid mesh pos (z 1)
  obtain ⟨⟨d,md,dl,hd⟩,⟨d',md',dh,hd'⟩⟩ := split_mid mesh pos (z 2)
  have ss := original_source D dom z (w.sep.order.trans w.sep.right)
  have st := original_target D dom z (w.sep.left.trans w.sep.order) w.ordered.2
  constructor
  · let q : Shifted D z r := ⟨a',b,c',d,ma',mb,mc',md,ha',hb,hc',hd⟩
    refine ⟨q,measureReal_mono ?_⟩
    rintro ω ⟨x,hx,y,hy,path⟩
    rw [q.source] at hx
    rw [q.target] at hy
    refine ⟨x,?_,y,?_,path⟩
    · rw [ss]
      refine tiles_mono D ?_ hx
      exact fun _ h => ⟨ah.trans_le h.1,h.2.trans_lt bl⟩
    · rw [st]
      refine tiles_mono D ?_ hy
      exact fun _ h => ⟨ch.trans_le h.1,h.2.trans_lt dl⟩
  · let q : Shifted D z r := ⟨a,b',c,d',ma,mb',mc,md',ha,hb',hc,hd'⟩
    refine ⟨q,measureReal_mono ?_⟩
    rintro ω ⟨x,hx,y,hy,path⟩
    rw [ss] at hx
    rw [st] at hy
    refine ⟨x,?_,y,?_,path⟩
    · rw [q.source]
      refine tiles_mono D ?_ hx
      exact fun _ h => ⟨(al.trans h.1).le,(h.2.trans bh).le⟩
    · rw [q.target]
      refine tiles_mono D ?_ hy
      exact fun _ h => ⟨(cl.trans h.1).le,(h.2.trans dh).le⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
