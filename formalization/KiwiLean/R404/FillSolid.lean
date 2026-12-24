import KiwiLean.R404.FillRim

/-! # Painting a square the color of its center

An initial four-arm configuration and the exclusion of just the
two ordinary five-arm events suffice for both directions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}

def solid (i : Site) (r : ℕ) (u : Config) : Config :=
  fun z => if z ∈ boxAround i r then u i else u z

theorem solid_same : EqOn u (solid i r u) (boxAround i r)ᶜ := by
  intro z hz
  simp [solid,show z∉boxAround i r from hz]

theorem solid_shift (i : Site) (r : ℕ) (u : Config) :
    shiftConfig i (solid i r u) = solid 0 r (shiftConfig i u) := by
  funext z
  simp [shiftConfig,solid,boxAround,origin_dist_moved]

theorem solid_rim (wide : r+1 < s) (arms : physicalArms 0 s u) (ok : safe u r s)
    (hx : latticeDist 0 x = s) (hy : latticeDist 0 y = s) :
    Walk (palette s u a) x y ↔ Walk (palette s (solid 0 r u) a) x y := by
  have same : EqOn u (solid 0 r u) (boxAround 0 r)ᶜ := solid_same
  have sub : shellSites r s u a ⊆ palette s (solid 0 r u) a :=
    (widen le_rfl le_rfl same _).trans shell_in
  have back : shellSites r s (solid 0 r u) a ⊆ palette s u a :=
    (widen le_rfl le_rfl same.symm _).trans shell_in
  obtain ⟨A,loc⟩ := (at_origin ..).mp arms
  obtain ⟨F⟩ := make_fan wide A loc
  by_cases col : u 0 = a
  · constructor
    · have good : palette s u a ⊆ palette s (solid 0 r u) a := by
        intro z hz
        exact ⟨hz.1,by simp [solid,col,hz.2]⟩
      exact Walk.mono good
    intro path
    rcases reach_or_pass wide hx path with stay|⟨P,rfl⟩
    · exact stay.mono back
    rcases reach_or_pass wide hy path.symm with stay|⟨Q,rfl⟩
    · exact stay.symm.mono back
    exact (passage_center F ok (movePass P same.symm) col).trans
      (passage_center F ok (movePass Q same.symm) col).symm
  constructor
  · intro path
    rcases reach_or_pass wide hx path with stay|⟨P,rfl⟩
    · exact stay.mono sub
    rcases reach_or_pass wide hy path.symm with stay|⟨Q,rfl⟩
    · exact stay.symm.mono sub
    exact (passage_away F ok P Q col path).mono sub
  have good : palette s (solid 0 r u) a ⊆ palette s u a := by
    intro z hz
    refine ⟨hz.1,?_⟩
    have e := hz.2
    unfold solid at e
    split at e
    · exact (col e).elim
    exact e
  exact Walk.mono good

#print axioms solid_rim
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
