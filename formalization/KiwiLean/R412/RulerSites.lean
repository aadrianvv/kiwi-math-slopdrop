import KiwiLean.R412.ProjectedTracks

/-!
# R412: the actual anchor lists on projected geodesics

Each list covers its track to within 64 D, and except when there
are only the two endpoints it is 32 D separated. Index the anchors
by the actual sites, without discarding duplicate graph vertices
between different tracks. This gives a 69 D cover of all vertices.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
namespace Adaptive.Ruler

variable {X : Type*} {n : ℕ} {D : ℝ} (A : Ruler X n D)

theorem site_cover (x : X) :
    ∃ i, |A.ρ (A.site i)-A.ρ x| ≤ 64*D := by
  suffices hh : ∀ j, A.ρ x ≤ A.ρ (A.site j) →
      ∃ i, |A.ρ (A.site i)-A.ρ x| ≤ 64*D from
    hh (Fin.last n) (by rw [A.last]; exact (A.bounds x).2)
  intro j hj
  induction j using Fin.induction with
  | zero =>
    refine ⟨0,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hj),A.first,A.origin]
    linarith [(A.bounds x).1,A.hd]
  | succ i ih =>
    rcases le_or_gt (A.ρ x) (A.ρ (A.site i.castSucc)) with h|h
    · exact ih h
    exact ⟨i.succ,by rw [abs_of_nonneg (sub_nonneg.mpr hj)]; linarith [(A.steps i).2]⟩

theorem site_separated (hn : 1 < n) {i j : Fin (n+1)} (hne : i ≠ j) :
    32*D ≤ |A.ρ (A.site i)-A.ρ (A.site j)| := by
  have hm : Monotone (fun k => A.ρ (A.site k)) :=
    Fin.monotone_iff_le_succ.mpr (fun k => sub_nonneg.mp (A.steps k).1)
  have hu {a b : Fin (n+1)} (h : a < b) : 32*D ≤ A.ρ (A.site b)-A.ρ (A.site a) := by
    let i : Fin n := ⟨a.val,by omega⟩
    have hg : 32*D ≤ A.ρ (A.site i.succ)-A.ρ (A.site a) :=
      A.gaps.resolve_left hn.not_ge i
    exact hg.trans (sub_le_sub (hm (show i.succ ≤ b from h)) le_rfl)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_sub_comm]
    exact (hu h).trans (le_abs_self _)
  exact (hu h).trans (le_abs_self _)

end Adaptive.Ruler

namespace Routing.Scheme
open Adaptive Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] (R : Scheme X J I B L E)

abbrev Slots := Σ e, Fin (R.steps e+1)

def atSlot (a : R.Slots) := (R.ruler a.1).site a.2

variable {R} (P : R.Tracks)

structure Tracks.Anchors where
  index : J ≃ R.Slots
  placed : ∀ j, R.anchor j = R.atSlot (index j)
  belongs : ∀ e i, (R.ruler e).site i ∈ (P.walk e).support

namespace Tracks.Anchors

variable {P} (W : P.Anchors)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (H : R.LocalTests)

include W H

theorem cover (x : X) : ∃ j, gd R.graph (R.anchor j) x ≤ 69*R.D := by
  obtain ⟨e,_,z,hz,hx⟩ := P.cover x
  obtain ⟨i,hi⟩ := (R.ruler e).site_cover z
  have hh := (P.speed H (W.belongs e i) hz).trans hi
  obtain ⟨j,hj⟩ := W.index.surjective ⟨e,i⟩
  refine ⟨j,?_⟩
  rw [W.placed,hj]
  change gd R.graph ((R.ruler e).site i) x ≤ _
  rw [gd_sym] at hx
  linarith [gd_tri H.connected ((R.ruler e).site i) z x]

theorem near (hd : Coarse.delta R.b ≤ R.Δ) (x : X) :
    ∃ j, gd R.graph (R.anchor j) x ≤ R.Δ*R.D := by
  obtain ⟨j,hj⟩ := W.cover H x
  have hh : (69:ℝ) ≤ Coarse.delta R.b := by
    unfold Coarse.delta
    have ht : (1:ℝ) ≤ ((R.b:ℝ)+1)^4 := one_le_pow₀ (by simp)
    linarith
  exact ⟨j,hj.trans (mul_le_mul_of_nonneg_right (hh.trans hd) (by positivity))⟩

end Tracks.Anchors
end Routing.Scheme
end KiwiLean.R412
