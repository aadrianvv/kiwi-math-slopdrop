import KiwiLean.R398.HalfRingBoxArm

/-!
# Exact annular locality for ordinary box arms

An arm between two integer radii has a witness in the annulus from
the last visit to the inner sphere up to the first exit of the outer
box. The two endpoints are included in its support.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real
open scoped Topology
noncomputable section

def boxLayer (c : Site) (a b : ℕ) := {x | a ≤ latticeDist c x} ∩ boxAround c (b+1)

def boxWitness (c : Site) (a b : ℕ) (E : Set Site) : Prop :=
  ∃ x ∈ boxAround c a, ∃ y ∉ boxAround c b, Walk (E ∩ boxLayer c a b) x y

variable {a b : ℕ} {c x y : Site} {E : Set Site}

theorem boxLayer.finite (c : Site) (a b : ℕ) : (boxLayer c a b).Finite :=
  (finite_boxAround c (b+1)).subset inter_subset_right

theorem box_progress (ab : a ≤ b) (hx : x ∈ boxAround c a) (w : Walk E x y) :
    boxWitness c a b E ∨ latticeDist c y < a ∨
      (latticeDist c y ≤ b ∧ ∃ t ∈ boxAround c a, Walk (E ∩ boxLayer c a b) t y) := by
  change latticeDist c x ≤ a at hx
  obtain ⟨mem,path⟩ := w
  induction path with
  | refl =>
    rcases hx.lt_or_eq with lo|eq
    · exact Or.inr (Or.inl lo)
    exact Or.inr (Or.inr ⟨hx.trans ab,x,hx,Walk.refl ⟨mem,eq.ge,(hx.trans ab).trans (by omega)⟩⟩)
  | @tail j k prev e ih =>
    have step := (latticeDist_triangle c j k).trans
      (Nat.add_le_add_left (adjacent_latticeDist_le_one e.1) _)
    by_cases small : latticeDist c k < a
    · exact Or.inr (Or.inl small)
    rcases ih with ok|low|⟨mid,t,ht,tail⟩
    · exact Or.inl ok
    · have eq : latticeDist c k = a := by omega
      exact Or.inr (Or.inr ⟨eq.le.trans ab,k,eq.le,Walk.refl ⟨e.2,eq.ge,
        (eq.le.trans ab).trans (by omega)⟩⟩)
    have inside : k ∈ boxLayer c a b := ⟨le_of_not_gt small,show latticeDist c k ≤ b+1 by omega⟩
    have path := tail.tail e.1 ⟨e.2,inside⟩
    by_cases inb : latticeDist c k ≤ b
    · exact Or.inr (Or.inr ⟨inb,t,ht,path⟩)
    exact Or.inl ⟨t,ht,k,inb,path⟩

theorem boxArm_iff (ab : a ≤ b) {ω : Config} :
    ω ∈ BoxArm c a b ↔ boxWitness c a b (openSites ω) := by
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    exact (box_progress ab hx w).resolve_right (fun k => hy
      (k.elim (fun l => l.le.trans ab) (fun r => r.1)))
  · rintro ⟨x,hx,y,hy,w⟩
    exact ⟨x,hx,y,hy,w.mono inter_subset_left⟩

theorem boxArm_local (c : Site) (ab : a ≤ b) : SiteLocal (boxLayer c a b) (BoxArm c a b) := by
  intro ω ν he
  have eq : openSites ω ∩ boxLayer c a b = openSites ν ∩ boxLayer c a b := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  rw [boxArm_iff ab,boxArm_iff ab,boxWitness,boxWitness,eq]

end
end KiwiLean.R398.Arm
