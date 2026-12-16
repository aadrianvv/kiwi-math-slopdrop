import KiwiLean.R398.KSHexObservable
import KiwiLean.R398.CardyFiniteData

/-!
# Positioning the three actual anchor midpoints

The first mark is the pointed chart's zero. The next two marks are
read without changing the boundary orientation. Interior midpoints
and the open arcs avoid all three anchors, so these points always
use the genuine finite observable.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

namespace Anchors

variable {V : Set Site} {D : Pointed V} {z : Triple} {t : ℝ} {i : ℕ} {A : Anchors V}

def angles (z : Triple) : Fin 3 → ℝ := ![0,z 0,z 1]

def Positioned (A : Anchors V) (D : Pointed V) (z : Triple) :=
  ∀ i, point (A.mid i) = D.edge (angles z i)

theorem angle_mem (w : SC.Wide z) (j : Fin 3) : angles z j ∈ Icc 0 (z 1) := by
  fin_cases j <;> norm_num [angles] <;> (try constructor) <;> linarith only [w.start,w.next]

theorem angle_inj (w : SC.Wide z) : Function.Injective (angles z) := by
  intro j k eq
  fin_cases j <;> fin_cases k <;> norm_num [angles] at eq ⊢ <;>
    linarith only [w.start,w.next,eq]

theorem exposed_mid (mid : SC.Mid D t) :
    ∃ m : Mid, point m = D.edge t ∧
      ((face₀ m ∈ V ∧ face₁ m ∉ V) ∨ (face₁ m ∈ V ∧ face₀ m ∉ V)) := by
  obtain ⟨x,y,e,h⟩ := mid
  obtain ⟨m,eq,side⟩ := midpoint_realized e.adj
  refine ⟨m,eq.trans h.symm,?_⟩
  rcases side with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl (by rw [l,r];exact ⟨e.inside,e.outside⟩)
  exact Or.inr (by rw [l,r];exact ⟨e.inside,e.outside⟩)

theorem exists_positioned (marks : SC.MidMarks D z) (w : SC.Wide z) :
    ∃ A : Anchors V, A.Positioned D z := by
  have hm (j : Fin 3) : SC.Mid D (angles z j) := by
    fin_cases j
    · exact marks.1
    · exact marks.2 0
    exact marks.2 1
  choose m pos exposed using fun j => exposed_mid (hm j)
  refine ⟨⟨m,exposed,?_⟩,pos⟩
  intro j k eq
  apply angle_inj w
  exact D.edge_inj (by linarith only [w.last,w.endpt]) (angle_mem w j) (angle_mem w k)
    (by rw [← pos,← pos,eq])

theorem interior_mid (A : Anchors V) {u : ℂ} (e : SC.InteriorMid V u) :
    ∃ m, A.Good m ∧ point m = u := by
  obtain ⟨x,hx,y,hy,adj,rfl⟩ := e
  obtain ⟨m,eq,side⟩ := midpoint_realized adj
  refine ⟨m,?_,eq⟩
  rcases side with ⟨l,r⟩|⟨l,r⟩
  · exact A.good_of_interior (l.symm ▸ hx) (r.symm ▸ hy)
  exact A.good_of_interior (l.symm ▸ hy) (r.symm ▸ hx)

theorem Positioned.arc_mid (pos : A.Positioned D z) (w : SC.Wide z)
    (mid : SC.Mid D t) (arc : SC.OpenArc z i t) :
    ∃ m, A.Good m ∧ point m = D.edge t := by
  obtain ⟨m,eq,side⟩ := exposed_mid mid
  refine ⟨m,⟨side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),?_⟩,eq⟩
  rintro ⟨j,rfl⟩
  have ineq : 0 < t ∧ t < 2*π ∧ t ≠ z 0 ∧ t ≠ z 1 := by
    rcases arc with ⟨_,l,r⟩|⟨_,l,r⟩|⟨_,l,r⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;>
      linarith [w.start,w.next,w.last,w.endpt]
  have same : angles z j = t :=
    D.edge_inj (show max t (z 1) < 0+2*π by rw [max_lt_iff];constructor <;>
      linarith only [ineq.2.1,w.last,w.endpt])
      ⟨(angle_mem w j).1,(angle_mem w j).2.trans (le_max_right _ _)⟩
      ⟨ineq.1.le,le_max_left _ _⟩ ((pos j).symm.trans eq)
  fin_cases j
  · exact ineq.1.ne same
  · exact ineq.2.2.1 same.symm
  exact ineq.2.2.2 same.symm

end Anchors
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
