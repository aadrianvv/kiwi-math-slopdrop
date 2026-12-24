import KiwiLean.R404.Dec24GPSActualWiredSandwich
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R398.ArmDisk

/-! Discretized circular domains at arbitrary translated lattice centres,
and recentering of actual iid wired-site probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Metric KiwiLean.R398.Arm
open scoped ENNReal

theorem gps_center_distance (x y : Site) : dist (center x) (center y) = euclideanRadius (x-y) := by
  rw [center_dist,dist_eq_norm,euclideanRadius]
  have e : equilateral (x-y) + equilateral y = equilateral x := by rw [←equilateral_add,sub_add_cancel]
  rw [eq_sub_iff_add_eq.mpr e]

theorem lattice_circle_is_domain {q : Site} {r : ℝ} (rp : 0≤r) (hq : 0∈gpsCenterDisk (center q) r) :
    Domain (gpsCenterDisk (center q) r) := by
  let U:=gpsCenterDisk (center q) r
  have mem (x : Site) : x∈U ↔ x-q∈disk r := by change dist (center x) (center q) ≤ r ↔ _; rw [gps_center_distance];rfl
  have shift (x : Site) : q+x∈U ↔ x∈disk r := by rw [mem,show q+x-q=x by abel]
  have finite : U.Finite := ((disk_finite r).image (fun x : Site=>q+x)).subset (by
    intro x hx
    exact ⟨x-q,(mem x).mp hx,by dsimp only;abel⟩)
  have cone {x : Site} (hx : x∈U) : Walk U q x := by
    have H := (disk_walk rp ((mem x).mp hx)).add_left q (V:=U) (fun w h => (shift w).mpr h)
    rwa [add_zero,show q+(x-q)=x by abel] at H
  refine ⟨finite,hq,fun x hx=>(walk_reverse (cone hq)).trans (cone hx),?_⟩
  intro x hx R
  obtain ⟨y,walk,large⟩ := (disk_domain rp).2.2.2 (x-q) (fun h => hx ((mem x).mpr h)) (R+euclideanRadius q)
  have shifted := walk.add_left q (V:=Uᶜ) (fun t ht h=>ht ((shift t).mp h))
  rw [show q+(x-q)=x by abel] at shifted
  refine ⟨q+y,shifted,?_⟩
  have e : equilateral y = equilateral (q+y)-equilateral q := by rw [equilateral_add];abel
  have bd := norm_sub_le (equilateral (q+y)) (equilateral q)
  rw [←e] at bd
  change R<‖equilateral (q+y)‖
  change R+‖equilateral q‖ < ‖equilateral y‖ at large
  linarith only [large,bd]

theorem wire_antitone_sites {U V : Set Site} (uv : U⊆V) (ω : Config) : wired V ω ⊆ wired U ω := by
  rintro x ⟨y,ny,path⟩
  exact ⟨y,fun h => ny (uv h),path.mono (union_subset_union_right _ (compl_subset_compl.mpr uv))⟩

/-- All configurations, with no restriction on the domain or event. -/
theorem wired_recenter_sample (U : Set Site) (z : Site) (ω : Config) :
    z∈wired U ω ↔ 0∈wired ((fun s : Site => z+s) ⁻¹' U) (shiftConfig z ω) := by
  constructor
  · rintro ⟨y,ny,walk⟩
    refine ⟨-z+y,?_,?_⟩
    · change z+(-z+y)∉U
      simpa only [←add_assoc,add_neg_cancel,zero_add] using ny
    · have h := walk.add_left (-z) (V:=openSites (shiftConfig z ω) ∪ ((fun s : Site => z+s) ⁻¹' U)ᶜ) (by
        intro s hs
        rcases hs with h|h
        · left
          change ω (z+(-z+s)) = true
          rwa [←add_assoc,add_neg_cancel,zero_add]
        · right
          change z+(-z+s)∉U
          rwa [←add_assoc,add_neg_cancel,zero_add])
      rwa [neg_add_cancel] at h
  · rintro ⟨y,ny,walk⟩
    refine ⟨z+y,ny,?_⟩
    have h := walk.add_left z (V:=openSites ω ∪ Uᶜ) (by intro s hs;rcases hs with h|h;exact Or.inl h;exact Or.inr h)
    rwa [add_zero] at h

theorem anchored_wired_price {U : Set Site} {z : Site} (hz : z∈U) :
    (siteLaw critical).real {ω | z∈wired U ω} = armProb ((fun s : Site => z+s) ⁻¹' U) := by
  let D: Set Site := (fun s : Site => z+s) ⁻¹' U
  have h0 : 0 ∈ D := by change z+0∈U;simpa only [add_zero] using hz
  have e : {ω | z∈wired U ω} = shiftConfig z ⁻¹' {ν | BoundaryArm D ν} := by
    ext w
    exact (wired_recenter_sample U z w).trans (boundary_iff_wired h0).symm
  rw [e,←map_measureReal_apply (measurePreserving_shiftConfig critical z).measurable (boundary_measurable D),
    (measurePreserving_shiftConfig critical z).map_eq]
  rfl

#print axioms lattice_circle_is_domain
#print axioms anchored_wired_price
end KiwiLean.R404.Triangular.RecordCross
end
