import KiwiLean.R398.PeelMarks

/-!
# Literal source and target after revealing a tile

No source-incidence rule, target preservation rule or locality of
crossings is postulated here. All three follow from the midpoint
description and the orientation of the retained interval.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Splice

variable {V : Set Site} {p x y : Site} {D : Pointed V} {G : Gap D p} (S : Splice G)

theorem new_lt (c : Bool) (e : Exposed (keep V p) x p) {d : ℝ} (mid : 1/2 ≤ distEnd d) :
    (G.next c).offset (middle x p) < S.carry c d ↔ c = true := by
  have keep := S.central mid
  have eq := S.new_before c e keep.1
  rwa [width,last,ite_eq_left keep.2] at eq

theorem old_lt (c : Bool) (e : Exposed V x y) (hx : x ∈ keep V p) {d : ℝ}
    (mid : 1/2 ≤ distEnd d) :
    (G.next c).offset (middle x y) < S.carry c d ↔ D.offset (middle x y) < d := by
  obtain ⟨mem,same⟩ := S.mid_carry e hx c
  rw [same,S.carry_mono c |>.lt_iff_lt mem (S.central mid)]

theorem old_gt (c : Bool) (e : Exposed V x y) (hx : x ∈ keep V p) {d : ℝ}
    (mid : 1/2 ≤ distEnd d) :
    S.carry c d < (G.next c).offset (middle x y) ↔ d < D.offset (middle x y) := by
  obtain ⟨mem,same⟩ := S.mid_carry e hx c
  rw [same,S.carry_mono c |>.lt_iff_lt (S.central mid) mem]

theorem source (c : Bool) (dom : Domain (keep V p)) (hx : x ∈ keep V p) {a : Triple}
    (mid : 1/2 ≤ distEnd (a 0)) :
    x ∈ ((G.next c).quad dom (S.move_marks c a)).source ↔
      x ∈ (D.quad G.dom a).source ∨ c = true ∧ adjacent p x := by
  constructor
  · rintro ⟨y,e,before⟩
    rcases e.split with old|eq
    · exact Or.inl ⟨y,old,(S.old_lt c old hx mid).mp before⟩
    · subst y
      exact Or.inr ⟨(S.new_lt c e mid).mp before,adjacent_symm e.adj⟩
  · rintro (⟨y,e,before⟩|⟨eq,adj⟩)
    · exact ⟨y,e.persists hx,(S.old_lt c e hx mid).mpr before⟩
    · have e : Exposed (keep V p) x p :=
        ⟨hx,fun inK => (keep_mem inK).2 rfl,adjacent_symm adj⟩
      exact ⟨p,e,(S.new_lt c e mid).mpr eq⟩

theorem target (c : Bool) (dom : Domain (keep V p)) (hx : x ∈ keep V p) {a : Triple}
    (mid : ∀ k, 1/2 ≤ distEnd (a k)) :
    x ∈ ((G.next c).quad dom (S.move_marks c a)).target ↔ x ∈ (D.quad G.dom a).target := by
  constructor
  · rintro ⟨y,e,after,before⟩
    rcases e.split with old|eq
    · exact ⟨y,old,(S.old_gt c old hx (mid 1)).mp after,(S.old_lt c old hx (mid 2)).mp before⟩
    · subst y
      have white := (S.new_lt c e (mid 2)).mp before
      exact False.elim (after.not_ge ((S.new_lt c e (mid 1)).mpr white).le)
  · rintro ⟨y,e,after,before⟩
    exact ⟨y,e.persists hx,(S.old_gt c e hx (mid 1)).mpr after,(S.old_lt c e hx (mid 2)).mpr before⟩

include S in
theorem target_inside {a : Triple} (mid : ∀ k, 1/2 ≤ distEnd (a k)) :
    (D.quad G.dom a).target ⊆ keep V p := by
  rintro x ⟨y,e,after,before⟩
  exact S.survives e ⟨(S.central (mid 1)).1.trans after,before.trans (S.central (mid 2)).2⟩

theorem reveal (c : Bool) (dom : Domain (keep V p)) {a : Triple}
    (mid : ∀ k, 1/2 ≤ distEnd (a k)) (e : Exposed V p y) (near : D.offset (middle p y) ≤ 2*S.r) :
    Reveal (D.quad G.dom a) ((G.next c).quad dom (S.move_marks c a)) p c where
  tile := G.member
  incident := ⟨y,e,by
    change D.offset (middle p y) < a 0
    linarith only [near,(le_min_iff.mp (mid 0)).1,S.small]⟩
  kept := rfl
  survives := fun _ h => S.target_inside mid h.1
  target _ hx := S.target c dom hx mid
  source _ hx := S.source c dom hx (mid 0)

end Splice
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
