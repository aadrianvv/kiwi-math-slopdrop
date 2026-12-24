import KiwiLean.R404.TriangularRectPivotalPaths
import KiwiLean.R398.Dec23RectangleCylinders
/-! An actual open pair to opposite horizontal sides and actual
closed pair to the other sides, all rooted at neighbors and avoiding
the undecided site, suffice for rectangular pivotality. No arm-distance
or probability approximation is hidden in this deterministic direction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology

/-- A real neighbor-to-side spoke avoiding the center throughout. -/
def ToSide (ω:Config)(color:Bool)(n:ℕ)(x v:Site):Prop :=
  ∃y:Site,adjacent x y ∧
    Walk ({z:Site|z≠x ∧ ω z=color}∩axisRectangle 0 0 n n) y v

def landed (n:ℕ)(x:Site):Set Config :=
  {ω|x∈axisRectangle 0 0 n n ∧ ∃l r b t:Site,
    l.1=0 ∧ r.1=(n:ℤ) ∧ b.2=0 ∧ t.2=(n:ℤ) ∧
    ToSide ω true n x l ∧ ToSide ω true n x r ∧ ToSide ω false n x b ∧ ToSide ω false n x t}

private theorem force_spoke {ω:Config}{color:Bool}{n:ℕ}{x v:Site}(h:ToSide ω color n x v)
    (hx:x∈axisRectangle 0 0 n n):
    Walk ({z:Site|(update ω x color) z=color}∩axisRectangle 0 0 n n) x v := by
  obtain ⟨y,e,w⟩:=h
  have p:Walk ({z:Site|(update ω x color) z=color}∩axisRectangle 0 0 n n) y v:=by
    apply w.mono
    intro z hz
    exact ⟨(update_of_ne hz.1.1 ..).trans hz.1.2,hz.2⟩
  have first:Walk ({z:Site|(update ω x color) z=color}∩axisRectangle 0 0 n n) x x:=
    Walk.refl ⟨update_self ..,hx⟩
  exact (first.tail e p.1).trans p

theorem four_landings_make_pivotal {n:ℕ}(hn:0<n)(x:Site):landed n x⊆{ω|pivotalRect n n x ω} := by
  rintro ω ⟨hx,l,r,b,t,hl,hr,hb,ht,L,R,B,T⟩
  have w:= (walk_reverse (force_spoke L hx)).trans (force_spoke R hx)
  have blk:=(walk_reverse (force_spoke B hx)).trans (force_spoke T hx)
  refine ⟨⟨l,r,hl,by simpa only [zero_add] using hr,w⟩,?_⟩
  rintro ⟨a,d,ha,hd,white⟩
  obtain ⟨z,hz,hz'⟩:=perpendicular_walks_meet hn inter_subset_right inter_subset_right ha hd hb
    (by simpa only [zero_add] using ht) white blk
  have op:(update ω x false) z=true:=hz.target_mem.1
  have cl:(update ω x false) z=false:=hz'.target_mem.1
  exact Bool.false_ne_true (cl.symm.trans op)

#print axioms four_landings_make_pivotal
end KiwiLean.R404.Triangular.Nolin