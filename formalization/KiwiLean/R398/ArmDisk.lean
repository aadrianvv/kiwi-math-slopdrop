import KiwiLean.R398.ArmDomain

/-!
# Digital disks are connected and have no holes

A decreasing step is always available away from the origin. A step
strictly increasing the Euclidean radius is available everywhere.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set
noncomputable section

private theorem compare {s t : Site}
    (lt : (s.1:ℝ)^2 + (s.1:ℝ)*s.2 + (s.2:ℝ)^2 <
          (t.1:ℝ)^2 + (t.1:ℝ)*t.2 + (t.2:ℝ)^2) :
    euclideanRadius s < euclideanRadius t := by
  rw [← euclideanRadius_sq, ← euclideanRadius_sq] at lt
  exact lt_of_not_ge fun h => lt.not_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem inward (s : Site) (nz : s ≠ 0) : ∃ t, adjacent t s ∧ euclideanRadius t < euclideanRadius s := by
  obtain ⟨x,y⟩ := s
  have n : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact nz (Prod.ext h.1 h.2)
  have cases : 2 ≤ 2*x+y ∨ 2*x+y ≤ -2 ∨ 2 ≤ x+2*y ∨ x+2*y ≤ -2 ∨
      2 ≤ x-y ∨ x-y ≤ -2 := by omega
  rcases cases with h|h|h|h|h|h
  · refine ⟨(x-1,y),Or.inl ⟨by simp,rfl⟩,compare ?_⟩
    have le : 2 ≤ 2*(x:ℝ)+y := by exact_mod_cast h
    simp
    linarith
  · refine ⟨(x+1,y),Or.inl ⟨by simp,rfl⟩,compare ?_⟩
    have le : 2*(x:ℝ)+y ≤ -2 := by exact_mod_cast h
    simp
    linarith
  · refine ⟨(x,y-1),Or.inr (Or.inl ⟨rfl,by simp⟩),compare ?_⟩
    have le : 2 ≤ (x:ℝ)+2*y := by exact_mod_cast h
    simp
    linarith
  · refine ⟨(x,y+1),Or.inr (Or.inl ⟨rfl,by simp⟩),compare ?_⟩
    have le : (x:ℝ)+2*y ≤ -2 := by exact_mod_cast h
    simp
    linarith
  · refine ⟨(x-1,y+1),Or.inr (Or.inr ⟨by dsimp;omega,by simp⟩),compare ?_⟩
    have le : 2 ≤ (x:ℝ)-y := by exact_mod_cast h
    simp
    linarith
  · refine ⟨(x+1,y-1),Or.inr (Or.inr ⟨by dsimp;omega,by simp⟩),compare ?_⟩
    have le : (x:ℝ)-y ≤ -2 := by exact_mod_cast h
    simp
    linarith

theorem outward (s : Site) : ∃ t, adjacent s t ∧ euclideanRadius s < euclideanRadius t := by
  obtain ⟨x,y⟩ := s
  rcases le_total 0 (2*(x:ℝ)+y) with h|h
  · refine ⟨(x+1,y),Or.inl ⟨by simp,rfl⟩,compare ?_⟩
    simp
    linarith
  · refine ⟨(x-1,y),Or.inl ⟨by simp,rfl⟩,compare ?_⟩
    simp
    linarith

theorem disk_finite (r : ℝ) : (disk r).Finite :=
  (finite_euclideanDisk (r+1)).subset fun _ h => lt_of_le_of_lt (show euclideanRadius _ ≤ r from h) (by linarith : r < r+1)

theorem disk_zero {r : ℝ} (rp : 0 ≤ r) : (0:Site) ∈ disk r := by
  change euclideanRadius 0 ≤ r
  rwa [euclideanRadius_zero]

theorem disk_walk {r : ℝ} (rp : 0 ≤ r) {x : Site} (hx : x ∈ disk r) : Walk (disk r) 0 x := by
  classical
  by_contra bad
  let L := (disk_finite r).toFinset.filter fun t => ¬ Walk (disk r) 0 t
  have mem (s : Site) : s ∈ L ↔ s ∈ disk r ∧ ¬ Walk (disk r) 0 s := by simp [L]
  obtain ⟨s,hs,minimal⟩ := Finset.exists_min_image L euclideanRadius ⟨x,(mem x).mpr ⟨hx,bad⟩⟩
  obtain ⟨sd,sw⟩ := (mem s).mp hs
  have nz : s ≠ 0 := by rintro rfl; exact sw (Walk.refl (disk_zero rp))
  obtain ⟨t,adj,lt⟩ := inward s nz
  have td : t ∈ disk r := lt.le.trans sd
  exact lt.not_ge (minimal t ((mem t).mpr ⟨td,fun w => sw (w.tail adj sd)⟩))

theorem escape {U : Set Site} {x : Site} (hx : x ∈ U)
    (step : ∀ s ∈ U, ∃ t ∈ U, adjacent s t ∧ euclideanRadius s < euclideanRadius t)
    (R : ℝ) : ∃ y, Walk U x y ∧ R < euclideanRadius y := by
  classical
  by_contra! bad
  let L := (disk_finite R).toFinset.filter (Walk U x)
  have mem (s : Site) : s ∈ L ↔ Walk U x s := by
    simp only [L,Finset.mem_filter,Set.Finite.mem_toFinset]
    exact and_iff_right_of_imp (bad s)
  obtain ⟨s,hs,maximal⟩ := Finset.exists_max_image L euclideanRadius ⟨x,(mem x).mpr (Walk.refl hx)⟩
  have w := (mem s).mp hs
  obtain ⟨t,td,adj,lt⟩ := step s w.target_mem
  exact lt.not_ge (maximal t ((mem t).mpr (w.tail adj td)))

theorem disk_domain {r : ℝ} (rp : 0 ≤ r) : Domain (disk r) := by
  refine ⟨disk_finite r,disk_zero rp,fun _ h => disk_walk rp h,?_⟩
  intro x hx R
  apply escape (U := (disk r)ᶜ) hx _ R
  intro s hs
  obtain ⟨t,e,lt⟩ := outward s
  exact ⟨t,fun h => hs (lt.le.trans h),e,lt⟩

end
end KiwiLean.R398.Arm
