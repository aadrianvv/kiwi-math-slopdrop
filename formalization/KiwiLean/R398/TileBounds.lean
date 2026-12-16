import KiwiLean.R398.ArmDomain

/-!
# Lattice Voronoi tiles and the conformal scale of a digital disk

Round the height first and the horizontal coordinate on the chosen row
second. The resulting lattice center is within one unit of the target.
No regularity estimate for conformal maps is required for this step.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Metric
noncomputable section

private theorem close_center (z : ℂ) : ∃ s : Site, dist z (center s) ≤ 1 := by
  let v : ℤ := round (z.im * 2 / Real.sqrt 3)
  let u : ℤ := round (z.re - (v:ℝ)/2)
  have sp : 0 < Real.sqrt 3 := by positivity
  have re : |z.re - ((u:ℝ) + v/2)| ≤ 1/2 := by
    rw [add_comm,← sub_sub]
    exact abs_sub_round _
  have im : |z.im - Real.sqrt 3 * (v:ℝ)/2| ≤ Real.sqrt 3/4 := by
    have le : |z.im * 2 / Real.sqrt 3 - v| ≤ 1/2 := abs_sub_round _
    rw [show z.im - Real.sqrt 3 * (v:ℝ)/2 =
      (z.im * 2 / Real.sqrt 3 - v) * (Real.sqrt 3/2) by field_simp,
      abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 3/2)]
    linarith [mul_le_mul_of_nonneg_right le (show 0 ≤ Real.sqrt 3/2 by positivity)]
  have re₂ := pow_le_pow_left₀ (abs_nonneg _) re 2
  have im₂ := pow_le_pow_left₀ (abs_nonneg _) im 2
  rw [sq_abs] at re₂ im₂
  refine ⟨(u,v),?_⟩
  rw [Complex.dist_eq_re_im,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  change (z.re-((u:ℝ)+v/2))^2 + (z.im-Real.sqrt 3 * (v:ℝ)/2)^2 ≤ (1:ℝ)^2
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem near_norm {z : ℂ} {s : Site} (h : dist z (center s) ≤ 1) :
    euclideanRadius s ≤ ‖z‖+1 := by
  rw [← center_norm]
  rw [dist_comm,dist_eq_norm] at h
  exact (norm_le_insert' _ z).trans (by linarith)

theorem tile_near (z : ℂ) : ∃ s : Site, z ∈ tile s := by
  classical
  obtain ⟨p,hp⟩ := close_center z
  let L := (finite_euclideanDisk (‖z‖+2)).toFinset
  have mem (s : Site) (h : dist z (center s) ≤ 1) : s ∈ L := by
    unfold L
    rw [Set.Finite.mem_toFinset]
    change euclideanRadius s < ‖z‖+2
    linarith [near_norm h]
  obtain ⟨s,_,small⟩ := Finset.exists_min_image L (fun q => dist z (center q)) ⟨p, mem p hp⟩
  refine ⟨s,?_⟩
  intro q
  rcases le_total (dist z (center q)) 1 with h|h
  · exact small q (mem q h)
  · exact (small p (mem p hp)).trans (hp.trans h)

theorem tile_bound {z : ℂ} {s : Site} (h : z ∈ tile s) : dist z (center s) ≤ 1 := by
  obtain ⟨p,hp⟩ := close_center z
  exact (h p).trans hp

theorem disk_inner (r : ℝ) : ball (0:ℂ) (r-1) ⊆ tileRegion (disk r) := by
  apply interior_maximal _ isOpen_ball
  intro z hz
  obtain ⟨s,hs⟩ := tile_near z
  rw [mem_ball,dist_zero_right] at hz
  have m : s ∈ disk r := by
    change euclideanRadius s ≤ r
    linarith [near_norm (tile_bound hs)]
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨m,hs⟩⟩

theorem disk_outer (r : ℝ) : tileRegion (disk r) ⊆ closedBall (0:ℂ) (r+1) := by
  intro z hz
  obtain ⟨s,h⟩ := mem_iUnion.mp (interior_subset hz)
  obtain ⟨m,hs⟩ := mem_iUnion.mp h
  change euclideanRadius s ≤ r at m
  rw [mem_closedBall,dist_zero_right]
  have bd := tile_bound hs
  rw [dist_eq_norm] at bd
  exact (norm_le_insert' z (center s)).trans (by rw [center_norm];linarith)

theorem crad_bounds {D : Set ℂ} {r R : ℝ} (rp : 0 < r)
    (inner : ball (0:ℂ) r ⊆ D) (outer : D ⊆ closedBall (0:ℂ) R) :
    r ≤ crad D ∧ crad D ≤ R := by
  let T := {t | ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) D ∧ ‖deriv f 0‖ = t}
  have bound : ∀ t ∈ T, t ≤ R := by
    rintro t ⟨f,f₀,fd,fdisk,rfl⟩
    have h : MapsTo f (ball 0 1) (closedBall (f 0) R) := by
      rw [f₀]
      exact fun _ hx => outer (fdisk hx)
    simpa only [div_one] using Complex.norm_deriv_le_div_of_mapsTo_ball fd h zero_lt_one
  have witness : r ∈ T := by
    refine ⟨fun z => (r:ℂ)*z,by simp,by fun_prop,?_,?_⟩
    · intro z hz
      apply inner
      rw [mem_ball,dist_zero_right] at hz ⊢
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      exact mul_lt_of_lt_one_right rp hz
    · rw [((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)).deriv,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos rp]
  exact ⟨le_csSup ⟨R,bound⟩ witness,csSup_le ⟨r,witness⟩ bound⟩

theorem radius_disk {r : ℝ} (hr : 1 < r) :
    r-1 ≤ radius (disk r) ∧ radius (disk r) ≤ r+1 :=
  crad_bounds (sub_pos.mpr hr) (disk_inner r) (disk_outer r)

end
end KiwiLean.R398.Arm
