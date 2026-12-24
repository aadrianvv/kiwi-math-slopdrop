import KiwiLean.R404.CutoffDisks
import KiwiLean.R404.Dec23GPSPhysicalPivotExtraction

/-! # Closed disks and guarded crossings on the physical lattice

Route a path around the disks meeting the uncollared part of a
quad. Any remaining contact lies entirely inside a terminal
collar and disappears when the continuum crossing is trimmed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric
open scoped ENNReal Topology Classical

theorem protected_detour {R ρ : ℝ} (rp : 0 < R) (pos : 0 < ρ) (Q : Quad Plane)
    (sep : Disjoint (thickening ρ (side Q false)) (thickening ρ (side Q true)))
    {B : Finset Site} {r t : ℕ} {u : Config}
    (fine : (4/3 + 2*((t+r:ℕ):ℝ))/R < ρ/2)
    (wide : r+1 < t) (space : (B:Set Site).Pairwise fun i j => t+r < latticeDist i j)
    (arms : ∀ i ∈ B, physicalArms i t u)
    (safe : ∀ i ∈ B, shiftConfig i u ∉ phaseEvent 3 0 (r+1) t)
    (cross : crossed (region R (deleted B u)) Q) :
    almostCrossed (region R (painted B r u)) ρ Q := by
  let L := around rp Q
  let A := B.filter fun i => ∃ z ∈ L, z ∈ boxAround i r ∧ ¬tile R z ⊆ collar Q ρ
  let D := ((L:Set Site) ∩ frame R ρ Q) ∪ ⋃ i ∈ A, boxAround i t
  have fit (i) (hi : i ∈ A) :
      boxAround i t ⊆ frame R ρ Q ∧
        Disjoint (boxAround i t) (endTiles R Q false ∪ endTiles R Q true) := by
    obtain ⟨_,z,hz,zi,unc⟩ := Finset.mem_filter.mp hi
    obtain ⟨enough,away⟩ := protected_box rp hz unc fine
    have sub : boxAround i t ⊆ boxAround z (t+r) := by
      intro w hw
      have a : latticeDist i z ≤ r := zi
      have b : latticeDist i w ≤ t := hw
      have h := latticeDist_triangle z i w
      rw [latticeDist_comm z i] at h
      change latticeDist z w ≤ t+r
      omega
    exact ⟨sub.trans enough,away.mono_left sub⟩
  have fits : D ⊆ frame R ρ Q := by
    rintro z (h|h)
    · exact h.2
    obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp h
    exact (fit i hi).1 m
  let v : Config := fun i => if i ∈ L then deleted B u i else false
  have same : crossed (region R v) Q := by
    refine (GPSQuad.tile_reads Q ?_).mp cross
    intro i hi
    have il : i ∈ L := by simpa only [L,around,Set.Finite.mem_toFinset] using hi
    simp [v,il]
  have thin : (4/3:ℝ)/R < ρ := by
    rw [div_lt_iff₀ rp] at fine ⊢
    linarith only [fine,mul_pos pos rp,Nat.cast_nonneg (α:=ℝ) (t+r)]
  obtain ⟨x,hx,y,hy,path⟩ := discrete_of_crossed rp thin Q v same
  have first : Walk (openSites (deleted B u) ∩ D) x y := by
    apply path.mono
    rintro z ⟨col,h⟩
    change v z = true at col
    by_cases hz : z ∈ L
    · exact ⟨by simpa only [openSites,mem_ofPred,v,ite_eq_left hz] using col,Or.inl ⟨hz,h⟩⟩
    simp [v,hz] at col
  have room (i) (hi : i ∈ A) : boxAround i t ⊆ D :=
    fun _ h => Or.inr (mem_iUnion₂.mpr ⟨_,hi,h⟩)
  have away (i) (hi : i ∈ A) : t ≤ latticeDist i x ∧ t ≤ latticeDist i y := by
    have off := disjoint_left.mp (fit i hi).2
    exact ⟨le_of_not_gt fun h => off h.le (Or.inl hx),le_of_not_gt fun h => off h.le (Or.inr hy)⟩
  let U := (openSites (deleted B u) ∩ D) ∩ clear A r
  have path' : Walk U x y := detours wide (Finset.filter_subset _ _) space arms safe room away first
  let w : Config := fun z => decide (z ∈ U)
  have yes : w ∈ tubeEvent R ρ Q := by
    refine ⟨x,hx,y,hy,path'.mono ?_⟩
    exact fun z hz => ⟨decide_eq_true hz,fits hz.1.2⟩
  apply tube_trim pos sep _ (tube_of_discrete rp Q _ yes)
  rintro p ⟨hit,nc⟩
  obtain ⟨z,op,pt⟩ := mem_iUnion₂.mp hit
  obtain ⟨⟨col,wherez⟩,out⟩ := of_decide_eq_true (show decide (z ∈ U) = true from op)
  refine mem_iUnion₂.mpr ⟨z,(clear_open ..).mpr ⟨?_,?_⟩,pt⟩
  · change deleted B u z = true at col
    by_cases bz : z ∈ B
    · simp [deleted,bz] at col
    simpa only [openSites,mem_ofPred,deleted,ite_eq_right bz] using col
  intro i hi close
  rcases wherez with left|right
  · exact out i (Finset.mem_filter.mpr ⟨hi,z,left.1,close,fun h => nc (h pt)⟩) close
  obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp right
  by_cases eq : j = i
  · exact out i (eq ▸ hj) close
  have off := space (Finset.mem_filter.mp hj).1 hi eq
  have tri := latticeDist_triangle j z i
  rw [latticeDist_comm z i] at tri
  have a : latticeDist j z ≤ t := hz
  have b : latticeDist i z ≤ r := close
  omega

#print axioms protected_detour
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
