import KiwiLean.R412.RawColours
import KiwiLean.R412.BallTags

/-!
# R412: the large ball cannot pass a different mark

Read the old coordinates along a source shortest path. All
vertices stay within the single forced coordinate patch, so
passing any other mark would put a path vertex within D of it.
The test works for subdivision marks as well as seam marks.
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

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Readout.Marks

variable (M : R.Marks e J)

theorem bounded (k : Fin 5) {u v : X}
    (hu : gd G (M.mark k) u ≤ 500*J) (hv : gd G (M.mark k) v ≤ 500*J)
    (h : G.Adj u v) : |R.pos u - R.pos v| ≤ 1 := by
  have hc : R.Remote e u (2*D) := by
    intro w hw
    linarith [R.distant_neighbor (M.remote k) hu w hw,M.large,R.positive]
  exact (R.step (M.open_ball k hv) hc h.symm).2.2

theorem uncrossed (k j : Fin 5) (hne : k ≠ j) (hx : gd G (M.mark k) x ≤ 500*J)
    (between : (R.pos (M.mark k) ≤ R.pos (M.mark j) ∧ R.pos (M.mark j) ≤ R.pos x) ∨
      (R.pos x ≤ R.pos (M.mark j) ∧ R.pos (M.mark j) ≤ R.pos (M.mark k))) : False := by
  have hg : 1000*J < gd G (M.mark k) (M.mark j) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact M.apart _ _ h
    rw [gd_sym]; exact M.apart _ _ h
  have pass : ∃ v, gd G (M.mark k) v ≤ 500*J ∧ |R.pos v-R.pos (M.mark j)| ≤ 1 := by
    obtain ⟨w,hw⟩ := shortest_within R.connected hx
    rcases between with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · obtain ⟨v,hv,hh⟩ := walk_passes R.pos w h₁ h₂
        (fun _ hu _ hv => M.bounded k (hw _ hu) (hw _ hv))
      exact ⟨v,hw _ hv,hh⟩
    have hr (u : X) (hu : u ∈ w.reverse.support) : gd G (M.mark k) u ≤ 500*J :=
      hw _ (by simpa using hu)
    obtain ⟨v,hv,hh⟩ := walk_passes R.pos w.reverse h₁ h₂
      (fun _ hu _ hv => M.bounded k (hr _ hu) (hr _ hv))
    exact ⟨v,hr _ hv,hh⟩
  obtain ⟨v,hv,hv'⟩ := pass
  have hh := (R.inverse_pos ((M.open_ball k hv).trans (M.onEdge j).symm)).trans
    (mul_le_of_le_one_right R.positive.le hv')
  linarith [gd_tri R.connected (M.mark k) v (M.mark j),M.large,R.positive]

theorem between (k : Fin 5) (hx : gd G (M.mark k) x ≤ 500*J) :
    (∀ j < k, R.pos (M.mark j) < R.pos x) ∧ (∀ j > k, R.pos x < R.pos (M.mark j)) := by
  constructor
  · intro j hj
    exact lt_of_not_ge fun h => M.uncrossed k j hj.ne' hx (.inr ⟨h,(M.mono hj).le⟩)
  intro j hj
  exact lt_of_not_ge fun h => M.uncrossed k j hj.ne hx (.inl ⟨(M.mono hj).le,h⟩)

end Readout.Marks

namespace Shades

variable (A : H.Shades S C) (M : ∀ l : Long S, R.Marks l.val J)

theorem side_near (l : Long S) (k : Fin 3)
    (hx : gd G ((M l).mark (Posts.throat k)) x ≤ 500*J) :
    A.label M (R.edge x) (R.pos x) = Tripling.side A.links (l,k)
      (decide (R.pos ((M l).mark (Posts.throat k)) < R.pos x)) := by
  rw [(M l).open_ball _ hx]
  obtain ⟨hl,hr⟩ := (M l).between _ hx
  exact A.side M l k _ hl hr

end Shades
end Diagram
end KiwiLean.R412.Routing
