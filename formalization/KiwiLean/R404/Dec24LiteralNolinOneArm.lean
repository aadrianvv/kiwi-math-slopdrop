import KiwiLean.R404.Dec24SortedAxialPaths
import KiwiLean.R404.TriangularCylinderHarris
/-! Nolin (2008), §2.1, (5.5) and (6.1), at j=1 and n0=0.
The marked root and the outer rim endpoint are both uncolored in that
definition. Restoring the root costs a Bernoulli factor; dropping one
outer layer costs a change of radius by one. Thus Nolin need not be
quoted as a theorem about the distinct all-colored root cluster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Function
def oneMarker (n:ℕ) : Set Config := {ω| ∃ a b v:Site, adjacent 0 a ∧ adjacent b v ∧
  latticeDist 0 v=n ∧ Walk (openSites ω∩axialInterior 0 0 n) a b}
private theorem site_zero_of_level {a:Site}(h:latticeDist 0 a=0) : a=0 := by
  rcases a with ⟨i,j⟩
  have E:max i.natAbs j.natAbs=0:=by simpa only [latticeDist,sub_zero,siteRadius] using h
  have i0:i.natAbs=0:=Nat.eq_zero_of_le_zero ((le_max_left _ _).trans E.le)
  have j0:j.natAbs=0:=Nat.eq_zero_of_le_zero ((le_max_right _ _).trans E.le)
  exact Prod.ext (Int.natAbs_eq_zero.mp i0) (Int.natAbs_eq_zero.mp j0)
theorem colored_in_marker {n:ℕ}(hn:1<n) : fullPlaneArm 0 n ⊆ oneMarker n := by
  rintro ω ⟨x,far,w⟩
  obtain ⟨P⟩:=clip_axial (c:=0) (r:=0) (t:=n) (by omega) w (by simp [latticeDist,siteRadius]) far
  exact ⟨P.first,P.last,P.leave,(by simpa only [site_zero_of_level P.entryLevel] using P.entryStep),P.exitStep,P.exitLevel,P.traverse⟩
theorem marker_with_root {n:ℕ} :
    {ω:Config|ω 0=true} ∩ oneMarker (n+1) ⊆ fullPlaneArm 0 n := by
  rintro ω ⟨o,a,b,v,e,f,lev,w⟩
  have step:=lattice_step 0 f
  refine ⟨b,by omega,?_⟩
  exact ((Walk.refl o).tail e w.1.1).trans (w.mono inter_subset_left)
theorem marker_reads (n:ℕ):ReadsColors (boxAround 0 n) (oneMarker n) := by
  intro ω ν he
  have eq:openSites ω∩axialInterior 0 0 n=openSites ν∩axialInterior 0 0 n:=by
    ext x;constructor
    · rintro ⟨h,inX⟩
      exact ⟨(he (show x∈boxAround 0 n from inX.2.le)).symm.trans h,inX⟩
    · rintro ⟨h,inX⟩
      exact ⟨(he (show x∈boxAround 0 n from inX.2.le)).trans h,inX⟩
  simp only [oneMarker,mem_ofPred_eq,eq]
theorem marker_increasing (n:ℕ):IncreasingColors (oneMarker n) := by
  rintro ω ν ⟨a,b,v,e,f,lev,w⟩ bigger
  refine ⟨a,b,v,e,f,lev,?_⟩
  apply w.mono
  rintro x ⟨hx,hlevel⟩
  exact ⟨bigger x hx,hlevel⟩
theorem origin_factor {p:Set.Icc (0:ℝ) 1}(n:ℕ) :
    (p:ℝ)*(siteLaw p).real (oneMarker (n+1)) ≤ (siteLaw p).real (fullPlaneArm 0 n) := by
  rw [← open_site_mass p 0]
  have read:ReadsColors {0} {ω:Config|ω 0=true} := by
    intro ω ν he
    change (ω 0=true) ↔ (ν 0=true)
    rw [he (show (0:Site)∈({0}:Set Site) from mem_singleton _)]
  have inc:IncreasingColors {ω:Config|ω 0=true}:=fun _ _ h up=>up 0 h
  exact (siteLaw_finite_harris p (finite_singleton _) (finite_boxAround 0 _) read (marker_reads _) inc
     (marker_increasing _)).trans (measureReal_mono marker_with_root)
#print axioms colored_in_marker
#print axioms origin_factor
end KiwiLean.R404.Triangular.OrdinaryArms
