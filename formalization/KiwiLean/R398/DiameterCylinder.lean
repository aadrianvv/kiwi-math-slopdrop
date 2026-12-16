import KiwiLean.R398.DiameterEvents

/-! Exact finite tests for strict Euclidean diameter and polygon exit. This
uses no finiteness of the random cluster, only the unit edge bound. -/

namespace KiwiLean.R398

open Set
open KiwiLean.R404.Triangular
noncomputable section

def closedDisk (R : ℝ) : Set Site := {s | euclideanRadius s ≤ R}

theorem finite_closedDisk (R : ℝ) : (closedDisk R).Finite :=
  (finite_euclideanDisk (R+1)).subset fun s h => (show euclideanRadius s ≤ R from h).trans_lt (by linarith)

private theorem prefix_closedDisk {U : Set Site} {R : ℝ} (hR : 0 ≤ R) {x : Site}
    (h : Walk U 0 x) :
    Walk (U ∩ closedDisk R) 0 x ∨
      ∃ y, R < euclideanRadius y ∧ Walk (U ∩ closedDisk (R+1)) 0 y := by
  obtain ⟨h₀,hw⟩ := h
  induction hw with
  | refl =>
    exact Or.inl (Walk.refl ⟨h₀,by simpa only [closedDisk,mem_ofPred_eq,euclideanRadius_zero]⟩)
  | @tail y z _ he ih =>
    rcases ih with hw | hh
    · by_cases hz : euclideanRadius z ≤ R
      · exact Or.inl (hw.tail he.1 ⟨he.2,hz⟩)
      · have hb := adjacent_euclideanRadius_le he.1
        have hby : euclideanRadius y ≤ R := hw.target_mem.2
        have hw' : Walk (U ∩ closedDisk (R+1)) 0 y :=
          hw.mono (by intro w hw; exact ⟨hw.1,by
            have h := hw.2
            change euclideanRadius w ≤ R at h
            change euclideanRadius w ≤ R+1
            linarith⟩)
        exact Or.inr ⟨z,lt_of_not_ge hz,hw'.tail he.1 ⟨he.2,by
          change euclideanRadius z ≤ R+1
          linarith⟩⟩
    · exact Or.inr hh

def localCluster (R : ℝ) (ω : Config) : Set Site :=
  insert 0 {x | Walk (openSites ω ∩ closedDisk R) 0 x}

theorem localCluster_subset (R : ℝ) (ω : Config) :
    localCluster R ω ⊆ centeredCluster ω := by
  rintro x (h | h)
  · exact Or.inl h
  · exact Or.inr (mem_originCluster_iff_walk.mpr (h.mono inter_subset_left))

theorem localCluster_agrees {R : ℝ} {ω ν : Config}
    (h : ∀ x ∈ closedDisk R, ω x = ν x) :
    localCluster R ω = localCluster R ν := by
  have he : openSites ω ∩ closedDisk R = openSites ν ∩ closedDisk R := by
    ext x
    exact ⟨fun hx => ⟨(h x hx.2).symm.trans hx.1,hx.2⟩,
      fun hx => ⟨(h x hx.2).trans hx.1,hx.2⟩⟩
  simp only [localCluster,he]

private theorem prefix_centered {ω : Config} {x : Site} (hx : x ∈ centeredCluster ω)
    {R : ℝ} (hR : 0 ≤ R) : x ∈ localCluster (R+1) ω ∨
    ∃ y ∈ localCluster (R+1) ω, R < euclideanRadius y := by
  rcases hx with hz | hx
  · exact Or.inl (Or.inl hz)
  · rcases prefix_closedDisk hR (mem_originCluster_iff_walk.mp hx) with hw | hh
    · apply Or.inl
      right
      exact hw.mono (by intro w hw; exact ⟨hw.1,by
        have h := hw.2
        change euclideanRadius w ≤ R at h
        change euclideanRadius w ≤ R+1
        linarith⟩)
    · rcases hh with ⟨y,hy,hw⟩
      exact Or.inr ⟨y,Or.inr hw,hy⟩

theorem mem_diameterEvent_iff_local {r : ℝ} (hr : 0 ≤ r) {ω : Config} :
    ω ∈ diameterEvent r ↔
      ∃ x ∈ localCluster (r+1) ω, ∃ y ∈ localCluster (r+1) ω,
        r < ‖equilateral x-equilateral y‖ := by
  constructor
  · rintro ⟨x,hx,y,hy,hd⟩
    have help : ∀ w ∈ localCluster (r+1) ω, r < euclideanRadius w →
        ∃ x ∈ localCluster (r+1) ω, ∃ y ∈ localCluster (r+1) ω,
          r < ‖equilateral x-equilateral y‖ := by
      intro w hw h
      exact ⟨w,hw,0,mem_insert _ _,by simpa only [equilateral_zero,sub_zero,euclideanRadius] using h⟩
    rcases prefix_centered hx hr with hxl | ⟨z,hz,hzr⟩
    · rcases prefix_centered hy hr with hyl | ⟨z,hz,hzr⟩
      · exact ⟨x,hxl,y,hyl,hd⟩
      · exact help z hz hzr
    · exact help z hz hzr
  · rintro ⟨x,hx,y,hy,hd⟩
    exact ⟨x,localCluster_subset _ _ hx,y,localCluster_subset _ _ hy,hd⟩

theorem diameterEvent_agrees {r : ℝ} (hr : 0 ≤ r) {ω ν : Config}
    (agree : ∀ x ∈ closedDisk (r+1), ω x = ν x) :
    ω ∈ diameterEvent r ↔ ν ∈ diameterEvent r := by
  rw [mem_diameterEvent_iff_local hr,mem_diameterEvent_iff_local hr,localCluster_agrees agree]

/-- Every polygon test with thresholds at most B is determined by the
closed disk of radius B/cos(π/(2n))+1. No positive lower bound on the
individual thresholds is needed for this localization. -/
theorem mem_polygonHit_iff_local {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    {u : Dir n → ℝ} (hu : ∀ i, u i ≤ B) {ω : Config} :
    ω ∈ polygonHit n u ↔ ∃ i, ∃ x ∈ localCluster (B/shrink n+1) ω,
      u i < project (angle n i) (equilateral x) := by
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  constructor
  · intro h
    obtain ⟨i,x,hx,hlt⟩ := mem_iUnion.mp h
    rcases prefix_centered hx (div_nonneg hB hc.le) with hxl | ⟨y,hy,hyR⟩
    · exact ⟨i,x,hxl,hlt⟩
    · obtain ⟨j,hj⟩ := exists_project_ge (n := n) (by omega) (equilateral y)
      have hh := (div_lt_iff₀ hc).1 hyR
      change B < ‖equilateral y‖ * shrink n at hh
      exact ⟨j,y,hy,(hu j).trans_lt ((by linarith : B < shrink n * ‖equilateral y‖).trans_le hj)⟩
  · rintro ⟨i,x,hx,h⟩
    exact mem_iUnion.mpr ⟨i,x,localCluster_subset _ _ hx,h⟩

theorem polygonHit_agrees {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    {u : Dir n → ℝ} (hu : ∀ i, u i ≤ B) {ω ν : Config}
    (agree : ∀ x ∈ closedDisk (B/shrink n+1), ω x = ν x) :
    ω ∈ polygonHit n u ↔ ν ∈ polygonHit n u := by
  rw [mem_polygonHit_iff_local hn hB hu,mem_polygonHit_iff_local hn hB hu,
    localCluster_agrees agree]

end
end KiwiLean.R398
