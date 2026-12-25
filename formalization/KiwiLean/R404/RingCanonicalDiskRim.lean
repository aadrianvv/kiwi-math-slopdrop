import KiwiLean.R404.Dec24DiskBoundaryCoasts
/-! An actual family of nested finite triangular lattice boards approximating
all Euclidean disks with an absolute two-mesh radial error. At radius one
the board is exactly the single central site (its tile is the central hexagon).
Exterior connectivity is literal: this is a family of graph domains, not
an assumption on an unknown four-arm outer mask. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Filter KiwiLean.R398.Arm
def roundedDisk (r:ℝ):Set Site:=disk (max 0 (r-1))
theorem roundedDisk_nested : Monotone roundedDisk:=by
  intro r s le x hx
  exact le_trans hx (max_le_max_left 0 (sub_le_sub_right le 1))
theorem roundedDisk_domain (r:ℝ):Domain (roundedDisk r):=
  disk_domain (le_max_left 0 (r-1))
theorem roundedDisk_one : roundedDisk 1={(0:Site)}:=by
  ext x
  constructor
  · intro hx
    by_contra h
    obtain ⟨y,_,lt⟩:=inward x (show x ≠ 0 from h)
    have h0:euclideanRadius x ≤ 0:=by simpa only [roundedDisk,sub_self,max_self,disk,mem_ofPred_eq] using hx
    exact (not_lt_of_ge (show 0≤euclideanRadius y from norm_nonneg _)) (lt.trans_le h0)
  · rintro rfl
    exact disk_zero (le_max_left 0 (1-1))
theorem roundedDisk_circle {r:ℝ} (big:1≤r):BoundaryCircle (roundedDisk r) r 2 where
  sites_finite := disk_finite _
  origin := disk_zero (le_max_left 0 (r-1))
  edge_near := by
    intro x hx y hy adj
    have hu:euclideanRadius x≤r-1:=by simpa only [roundedDisk,disk,Set.mem_ofPred_eq,max_eq_right (sub_nonneg.mpr big)] using hx
    have hv: r-1<euclideanRadius y:=by
      apply lt_of_not_ge
      simpa only [roundedDisk,disk,Set.mem_ofPred_eq,max_eq_right (sub_nonneg.mpr big)] using hy
    refine ⟨center x,?_,?_⟩
    · intro t
      simp only [dist_self,dist_nonneg]
    · rw [center_norm,abs_le]
      constructor <;> linarith only [hu,hv,adjacent_euclideanRadius_le adj]
theorem roundedDisk_eventual_circle:∀ᶠ r in atTop,BoundaryCircle (roundedDisk r) r 2:=
  (eventually_ge_atTop (1:ℝ)).mono fun _ h=>roundedDisk_circle h
#print axioms roundedDisk_one
#print axioms roundedDisk_domain
#print axioms roundedDisk_eventual_circle
end KiwiLean.R404.Triangular.Clock

