import KiwiLean.R404.CutoffCellLaw

/-! # Exact occupancy of whole cells after conditioning on the critical field -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

def markedCells (M r n : ℕ) (p : Config × Config) :=
  (active (whole M r) n p).image (cell r)

def candidates (r n : ℕ) (w : Config) (j : Site) := pool (sites r j) n w

theorem candidates_disjoint (r n : ℕ) (w : Config) :
    Pairwise fun i j => Disjoint (candidates r n w i) (candidates r n w j) := by
  intro i j ne
  exact Finset.disjoint_left.mpr fun z hi hj =>
    ne (((mem_sites _ _ _).mp (Finset.mem_filter.mp hi).1).symm.trans
      ((mem_sites _ _ _).mp (Finset.mem_filter.mp hj).1))

theorem marked_subset (M r n : ℕ) (p : Config × Config) : markedCells M r n p ⊆ labels M := by
  intro j hj
  obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp hj
  exact (mem_whole M r z).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

theorem cell_absent {M r n : ℕ} (w a : Config) {j : Site} (hj : j ∈ labels M) :
    a ∈ fires (candidates r n w j) ∅ ↔ j ∉ markedCells M r n (w,a) := by
  change (candidates r n w j).filter (fun z => a z = true) = ∅ ↔ _
  rw [← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨h,f⟩ := Finset.mem_filter.mp hz
    obtain ⟨h,t⟩ := Finset.mem_filter.mp h
    have eq := (mem_sites _ _ _).mp h
    have mem := (mem_whole M r z).mpr (eq ▸ hj)
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,t⟩,f⟩,eq⟩
  intro h
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
  obtain ⟨h,f⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,t⟩ := Finset.mem_filter.mp h
  exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_sites _ _ _).mpr eq,t⟩,f⟩⟩

theorem marked_pattern {M : ℕ} (r n : ℕ) (w a : Config) {B : Finset Site} (sub : B ⊆ labels M) :
    a ∈ pattern (candidates r n w) (labels M) B ↔ markedCells M r n (w,a) = B := by
  have eq (j : Site) (hj : j ∈ labels M) : a ∈ records (candidates r n w) B j ↔
      (j ∈ markedCells M r n (w,a) ↔ j ∈ B) := by
    by_cases h : j ∈ B <;> simp only [records,h,ite_false,ite_true,mem_compl_iff,
      cell_absent w a hj,not_not,iff_true,iff_false]
  constructor
  · intro pat
    ext j
    by_cases hj : j ∈ labels M
    · exact (eq j hj).mp (pat j hj)
    exact iff_of_false (fun h => hj (marked_subset M r n _ h)) (fun h => hj (sub h))
  intro e j hj
  exact (eq j hj).mpr (by rw [e])

def maskValue (r : ℕ) (B : Finset Site) (w : Config) (E : Set Config) (x : ℝ) :=
  if mask r B w ∈ E then x else 0

theorem occupied_sum (M r n : ℕ) (w : Config) (E : Set Config) (q : Bias) :
    (siteLaw q).real {a | coarse (whole M r) n r (w,a) ∈ E} =
      ∑ B ∈ (labels M).powerset,
        maskValue r B w E (productWeight (labels M) B (voidProb q (candidates r n w))) := by
  let G := fun B => if mask r B w ∈ E then pattern (candidates r n w) (labels M) B else ∅
  have read (B : Finset Site) (hB : B ∈ (labels M).powerset) (a : Config) :
      a ∈ G B ↔ markedCells M r n (w,a) = B ∧ mask r B w ∈ E := by
    by_cases h : mask r B w ∈ E <;> simp [G,h,marked_pattern r n w a (Finset.mem_powerset.mp hB)]
  have eq : {a | coarse (whole M r) n r (w,a) ∈ E} = ⋃ B ∈ (labels M).powerset, G B := by
    ext a
    constructor
    · intro h
      have m := Finset.mem_powerset.mpr (marked_subset M r n (w,a))
      exact mem_iUnion₂.mpr ⟨_,m,(read _ m a).mpr ⟨rfl,h⟩⟩
    intro h
    obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp h
    obtain ⟨rfl,yes⟩ := (read _ hB a).mp h
    exact yes
  have off : Set.PairwiseDisjoint ((labels M).powerset:Set (Finset Site)) G := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun a x y =>
      ne (((read i hi a).mp x).1.symm.trans ((read j hj a).mp y).1)
  have meas (B : Finset Site) : MeasurableSet (G B) := by
    unfold G;split
    · exact pattern_meas ..
    exact MeasurableSet.empty
  rw [eq,measureReal_biUnion_finset off (fun B _ => meas B)]
  exact Finset.sum_congr rfl fun B _ => by
    by_cases h : mask r B w ∈ E <;>
      simp [maskValue,G,h,pattern_price q _ (candidates_disjoint r n w)]

#print axioms occupied_sum
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
