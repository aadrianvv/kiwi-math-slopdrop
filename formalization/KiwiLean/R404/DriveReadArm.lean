import KiwiLean.R404.DriveReadVote
import KiwiLean.R398.HalfRingBoxArm

/-! Search from whichever terminal lies farther from a given site.
The probability of examining that site vanishes uniformly in all
integer query geometries, by the critical one-arm bound. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

theorem arm {δ : ℝ} (p : 0 < δ) :
    ∃ r : ℕ, ∀ U S b x, Disjoint S (boxAround x r) →
      (crit).real (ask U S b x) ≤ δ := by
  obtain ⟨K,_,m⟩ := critical_boxArm_small δ p
  obtain ⟨L,_,w⟩ := critical_boxArmBlack_small δ p
  let r := (K+L)*20
  refine ⟨r,?_⟩
  intro U S b x dis
  have far (u) (s : u ∈ S) : u ∉ boxAround x r := disjoint_left.mp dis s
  have near (u) (h : adjacent u x) : u ∈ boxAround x 20 :=
    (adjacent_latticeDist_le_one (adjacent_symm h)).trans (by decide)
  have no : x ∉ S := fun s => far x s (by simp [boxAround,latticeDist_self])
  cases b
  · apply le_trans _ (w x 20 r le_rfl (by unfold r;omega))
    refine measureReal_mono ?_
    rintro ω (s|⟨u,s,v,e,t⟩)
    · exact (no s).elim
    refine ⟨v,near v e,u,far u s,(walk_reverse t).mono ?_⟩
    intro z h
    change (!ω z) = true
    simp [show ω z = false from h.2]
  apply le_trans _ (m x 20 r le_rfl (by unfold r;omega))
  refine measureReal_mono ?_
  rintro ω (s|⟨u,s,v,e,t⟩)
  · exact (no s).elim
  exact ⟨v,near v e,u,far u s,(walk_reverse t).mono fun _ h => h.2⟩

theorem small_search {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Query) (x : Site),
      (crit).real (sitesRead T n x) ≤ δ ∨ (crit).real (reverseRead T n x) ≤ δ := by
  obtain ⟨r,cost⟩ := arm p
  filter_upwards [eventually_gt_atTop (2*r)] with n big T x
  by_cases q : Disjoint (stretch T.P n).sites (boxAround x r)
  · exact Or.inl (cost _ _ _ _ q)
  refine Or.inr (cost _ _ _ _ (disjoint_left.mpr ?_))
  intro v t m
  obtain ⟨u,s,h⟩ := not_disjoint_iff.mp q
  have a : latticeDist x u ≤ r := h
  have b : latticeDist x v ≤ r := m
  have gap := stretch_gap T.geometry.off (by omega) s t
  have tri := latticeDist_triangle u x v
  rw [latticeDist_comm u x] at tri
  omega

#print axioms small_search

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
