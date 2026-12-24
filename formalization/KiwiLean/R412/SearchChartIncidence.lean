import KiwiLean.R412.SearchLegTransport
import KiwiLean.R412.ForestGeometry

/-! The finite row's renumbering respects incidence, all the cut and
endpoint cases, and the complete printed-word tests. It does not merely
preserve shortest-path lengths. No equality of finset list order across
unrelated name types is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412
open Adaptive
namespace Adaptive.Ruler
variable {X : Type*} {m n : ℕ} {a b : ℝ} (u : Ruler X m a) (v : Ruler X n b)

structure SameRead : Prop where
  left : u.left=v.left
  right : u.right=v.right
  radial : u.ρ=v.ρ
  paired : u.paired=v.paired
  tie : u.tied=v.tied
  norm : u.norm=v.norm

theorem SameRead.by_cast {v : Ruler X n a} (hn : m=n) (hh : u=hn.symm ▸ v) : SameRead u v := by
  subst n; subst u; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {u v} (H : SameRead u v)
include H in
theorem SameRead.end_iff (x : X) : u.endpoint x ↔ v.endpoint x := by simp only [endpoint,H.left,H.right]
include H in
theorem SameRead.attached_iff (x : X) : u.attached x ↔ v.attached x := by simp only [attached,H.end_iff,H.tie]
include H in
theorem SameRead.side_eq (k : Bool) (x : X) : u.side k x=v.side k x := by simp only [side,H.radial,H.right]
end Adaptive.Ruler

namespace StarPlan.Related
variable {X B C E L K : Type*} {A : Atlas X B L} {T : Atlas X C K}
  {P : StarPlan A E} {Q : StarPlan T E} {i : C ≃ B} {j : L ≃ K} (H : Related P Q i j)
include H
theorem path (x y : X) (p : Route L) : A.path x y p ↔ T.path x y (Route.rename j p) := by
  change p.valid A.graph (A.tag x) (A.tag y) ↔ _
  rw [H.tag x,H.tag y]
  exact Route.rename_valid A.graph T.graph j i.toEmbedding H.src H.dst _ _ _

theorem port (l : L) (x : X) : StarData.incident A l x ↔ StarData.incident T (j l) x := by
  simp only [StarData.incident,H.tag,H.src,H.dst,i.injective.eq_iff]

variable [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
omit [DecidableEq L] [DecidableEq K] in
theorem incident_at (x : X) (e : E) : P.incident x e ↔ Q.incident x e := by
  simp only [StarPlan.incident,H.tag,H.short]
  apply or_congr_right
  constructor
  · rintro ⟨l,hl,he⟩
    exact ⟨j l,(H.outgoing _ _).mp hl,(H.long l).symm.trans he⟩
  rintro ⟨k,hk,he⟩
  obtain ⟨l,rfl⟩ := j.surjective k
  exact ⟨l,(H.outgoing _ _).mpr hk,(H.long l).trans he⟩

variable {I I' : Type*} {N N' : ℕ} {S : Sheet X I B L E N} {U : Sheet X I' C K E N'}
  {P' : StarPlan S.atlas E} {Q' : StarPlan U.atlas E} (W : Related P' Q' i j)
  (d : S.D=U.D) (same : ∀ e,Ruler.SameRead (S.ruler e) (U.ruler e))
  (sup : ∀ e,S.support e=U.support e)
omit H
include W same in
omit [DecidableEq L] [DecidableEq K] in
theorem pinned_iff (l : L) (x : X) : P'.pinned l x ↔ Q'.pinned (j l) x := by
  simp only [StarPlan.pinned,W.gate,W.long,W.incident_at,fun e => (same e).tie]

include W same in
omit [DecidableEq L] [DecidableEq K] in
theorem together_iff (x y : X) : P'.together x y ↔ Q'.together x y := by
  simp only [StarPlan.together,W.tag,i.injective.eq_iff]
  apply or_congr_right
  constructor
  · rintro ⟨l,hl,hx,hy⟩
    exact ⟨j l,(W.path x y (.single l)).mp hl,(W.pinned_iff same l x).mp hx,
      W.rev l ▸ (W.pinned_iff same (S.atlas.rev l) y).mp hy⟩
  rintro ⟨k,hk,hx,hy⟩
  obtain ⟨l,rfl⟩ := j.surjective k
  exact ⟨l,(W.path x y (.single l)).mpr hk,(W.pinned_iff same l x).mpr hx,
    (W.pinned_iff same (S.atlas.rev l) y).mpr ((W.rev l).symm ▸ hy)⟩

include W sup same in
omit [DecidableEq L] [DecidableEq K] in
theorem pull_incidence (h : Q'.Incidence) : P'.Incidence where
  subs e x := by simp only [W.project,(same e).tie]; exact h.subs e x
  covers x e he := (sup e).symm ▸ h.covers x e ((W.incident_at x e).mp he)
  fresh c l hl := by
    obtain ⟨q,rfl⟩ := i.surjective c
    rw [W.long,W.short]
    exact h.fresh q (j l) ((W.outgoing q l).mp hl)
  injective c := by
    obtain ⟨q,rfl⟩ := i.surjective c
    intro l hl k hk he
    apply j.injective
    apply h.injective q ((W.outgoing q l).mp hl) ((W.outgoing q k).mp hk)
    exact (W.long l).symm.trans (he.trans (W.long k))

include W sup same in
omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem pull_situated (e : E) (h : Q'.Situated e) : P'.Situated e := by
  rcases h with ⟨k,hk,hl,hr,hs⟩|⟨c,hc,hs⟩
  · obtain ⟨l,rfl⟩ := j.surjective k
    exact Or.inl ⟨l,(W.long l).trans hk,(same e).left.trans (hl.trans (W.gate l).symm),
      (same e).right.trans (hr.trans (W.head l).symm),
      fun x hx => (W.port l x).mpr (hs x ((sup e) ▸ hx))⟩
  exact Or.inr ⟨i c,(W.short c).symm ▸ hc, fun x hx => (W.tag x).trans (congrArg i (hs x ((sup e) ▸ hx)))⟩

include W same in
omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem pull_gates (h : Q'.GateEnds) : P'.GateEnds := by
  intro e l
  apply ((same e).end_iff _).mpr
  rw [W.project,W.gate]
  exact h e (j l)

include W same in
omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem pull_aux {f g : X → Prop} (hf : ∀ x,f x ↔ g x) (h : Q'.AuxEnds g) : P'.AuxEnds f := by
  intro e x hx
  apply ((same e).attached_iff _).mpr
  rw [W.project]
  exact h e x ((hf x).mp hx)

omit W in
include d same in
omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
theorem field_sides (F : Parts X E) : S.Sides F ↔ U.Sides F := by
  simp only [Sheet.Sides,d,fun e => (same e).side_eq,fun e => (same e).attached_iff]

include W d same in
theorem pull_sides (h : Q'.LocalSides) : P'.LocalSides := by
  intro x y o ho
  have p := W.words x y (localRoute o)
  apply (ChartWord.sides_of_perm p S).mpr
  apply (field_sides d same _).mpr
  have tt : Route.rename j (localRoute o)=localRoute (o.map j) := by cases o <;> rfl
  change U.Sides (Q'.parts x y (Route.rename j (localRoute o)))
  rw [tt]
  exact h x y _ (tt ▸ (W.path x y (localRoute o)).mp ho)

#print axioms pull_incidence
#print axioms together_iff
#print axioms pull_sides
end StarPlan.Related
end KiwiLean.R412
