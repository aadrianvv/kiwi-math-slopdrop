import KiwiLean.R404.CutoffProtected
import KiwiLean.R404.CutoffFifthCost

/-! # The cell of a marked site can be deleted as a whole -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric
open scoped ENNReal Topology Classical

def cell (r : ℕ) (z : Site) : Site := (z.1/((r:ℤ)+1),z.2/((r:ℤ)+1))

theorem same_cell {r : ℕ} {x y : Site} (eq : cell r x = cell r y) :
    x ∈ boxAround y r := by
  have fit (a b : ℤ) (same : a/((r:ℤ)+1) = b/((r:ℤ)+1)) : (a-b).natAbs ≤ r := by
    let d := (r:ℤ)+1
    have pos : 0 < d := by unfold d;omega
    have h := Int.emod_add_mul_ediv a d
    rw [show a/d = b/d from same] at h
    have k := Int.emod_add_mul_ediv b d
    have hd : d = (r:ℤ)+1 := rfl
    have al := Int.emod_nonneg a pos.ne'
    have bl := Int.emod_nonneg b pos.ne'
    have au := Int.emod_lt_of_pos a pos
    have bu := Int.emod_lt_of_pos b pos
    omega
  exact max_le (fit _ _ (congrArg Prod.fst eq)) (fit _ _ (congrArg Prod.snd eq))

def mask (r : ℕ) (D : Finset Site) (u : Config) : Config :=
  fun i => if cell r i ∈ D then false else u i

def coarse (F : Finset Site) (n r : ℕ) (p : Config × Config) :=
  mask r ((active F n p).image (cell r)) p.1

theorem coarse_meas (F : Finset Site) (n r : ℕ) : Measurable (coarse F n r) := by
  apply Measurable.of_eval
  intro i
  have m : MeasurableSet {p | cell r i ∈ (active F n p).image (cell r)} := by
    have eq : {p | cell r i ∈ (active F n p).image (cell r)} =
        ⋃ j : Site, {p | j ∈ active F n p} ∩ {p | cell r j = cell r i} := by
      ext; simp [Finset.mem_image]
    rw [eq]
    apply MeasurableSet.iUnion
    intro j
    apply (mem_active _ _ _).inter
    by_cases h : cell r j = cell r i <;> simp [h]
  exact Measurable.ite m measurable_const ((measurable_pi_apply i).comp measurable_fst)

theorem coarse_le (F : Finset Site) (n r : ℕ) (p : Config × Config) :
    openSites (coarse F n r p) ⊆ openSites (after F n p) := by
  intro z h
  change mask r _ _ z = true at h
  change deleted _ _ z = true
  by_cases hit : cell r z ∈ (active F n p).image (cell r)
  · simp [mask,hit] at h
  have no : z ∉ active F n p := fun m => hit (Finset.mem_image_of_mem _ m)
  rw [deleted,ite_eq_right no]
  simpa only [mask,ite_eq_right hit] using h

theorem coarse_ge (F : Finset Site) (n r : ℕ) (p : Config × Config) :
    openSites (painted (active F n p) r p.1) ⊆ openSites (coarse F n r p) := by
  intro z h
  obtain ⟨col,out⟩ := (clear_open ..).mp h
  have no : cell r z ∉ (active F n p).image (cell r) := by
    intro yes
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp yes
    exact out i hi (same_cell eq.symm)
  change mask _ _ _ _ = true
  rw [mask,ite_eq_right no]
  exact col

theorem coarse_path {R ρ : ℝ} (rp : 0 < R) (pos : 0 < ρ) (Q : Quad Plane)
    (sep : Disjoint (thickening ρ (side Q false)) (thickening ρ (side Q true)))
    {F : Finset Site} {n m r t : ℕ} {p : Config × Config}
    (fine : (4/3 + 2*((t+r:ℕ):ℝ))/R < ρ/2)
    (rp' : 1 ≤ r) (wide : r+1 < t) (tn : t ≤ n) (gap : t+r ≤ m)
    (off : p ∉ collision F m n) (ok : p ∉ extras F r t)
    (cross : crossed (region R (after F n p)) Q) :
    almostCrossed (region R (coarse F n r p)) ρ Q := by
  let B := active F n p
  have event (i) (hi : i ∈ B) : i ∈ F ∧ physicalArms i n p.1 ∧ p.2 i = true := by
    obtain ⟨m,fire⟩ := Finset.mem_filter.mp hi
    obtain ⟨z,arms⟩ := Finset.mem_filter.mp m
    exact ⟨z,arms,fire⟩
  have space : (B:Set Site).Pairwise fun i j => t+r < latticeDist i j := by
    intro i hi j hj ne
    obtain ⟨fi,a,b⟩ := event i hi
    obtain ⟨_,c,d⟩ := event j hj
    exact lt_of_not_ge fun near =>
      off (mem_collision fi ne (near.trans gap) ⟨⟨a,c⟩,b,d⟩)
  have arms (i) (hi : i ∈ B) := physical_mono (by omega : 1 ≤ t) tn (event i hi).2.1
  have safe (i) (hi : i ∈ B) : shiftConfig i p.1 ∉ phaseEvent 3 0 (r+1) t := by
    intro yes
    obtain ⟨fi,full,fire⟩ := event i hi
    have tiny := physical_mono rp' (show r ≤ n by omega) full
    have small : physicalArms 0 r (shiftConfig i p.1) :=
      (physical_shift i 0 r p.1).mp (by simpa using tiny)
    exact ok (mem_iUnion₂.mpr ⟨i,fi,⟨(frozen_center ..).mpr small,yes⟩,fire⟩)
  obtain ⟨K,hK,conn,sub,left,right⟩ := protected_detour rp pos Q sep fine wide space arms safe cross
  refine ⟨K,hK,conn,sub.trans (inter_subset_inter Subset.rfl ?_),left,right⟩
  intro z hz
  obtain ⟨j,hj,inside⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨j,coarse_ge F n r p hj,inside⟩

#print axioms coarse_path
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
