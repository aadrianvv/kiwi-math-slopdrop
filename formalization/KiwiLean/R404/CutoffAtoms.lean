import KiwiLean.R404.CutoffResponse

/-! # Exact expansion in separated sets of marked sites

Condition on the critical field. The independent layer then
contributes a finite product over the initially important sites.
The observable inside the integral reads only the critical field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory ProbabilityTheory Filter GPSMarks GPSLocal
open scoped ENNReal Topology Classical

def fires (A B : Finset Site) : Set Config := {a | A.filter (fun i => a i = true) = B}
def atom (q : Bias) (A B : Finset Site) : ℝ :=
  if B ⊆ A then ∏ i ∈ A, (if i ∈ B then (q:ℝ) else 1-(q:ℝ)) else 0

theorem fires_pi (A B : Finset Site) (sub : B ⊆ A) :
    fires A B = (A:Set Site).pi (fun i => {decide (i ∈ B)}) := by
  ext a
  change A.filter (fun i => a i = true) = B ↔ ∀ i ∈ A, a i = decide (i ∈ B)
  constructor
  · intro eq i hi
    have test : a i = true ↔ i ∈ B := by rw [← eq,Finset.mem_filter,and_iff_right hi]
    exact Bool.eq_iff_iff.mpr (test.trans decide_eq_true_iff.symm)
  intro same
  ext i
  by_cases hi : i ∈ A
  · rw [Finset.mem_filter,and_iff_right hi,same i hi,decide_eq_true_eq]
  exact iff_of_false (fun h => hi (Finset.mem_filter.mp h).1) (fun h => hi (sub h))

theorem fires_empty (A B : Finset Site) (no : ¬B ⊆ A) : fires A B = ∅ :=
  Set.eq_empty_of_forall_notMem fun a h => no
    ((show A.filter (fun i => a i = true) = B from h) ▸ Finset.filter_subset _ _)

theorem measurable_fires (A B : Finset Site) : MeasurableSet (fires A B) := by
  by_cases sub : B ⊆ A
  · rw [fires_pi _ _ sub]
    exact MeasurableSet.pi A.countable_toSet (fun _ _ => measurableSet_singleton _)
  rw [fires_empty _ _ sub]
  exact MeasurableSet.empty

theorem fires_price (q : Bias) (A B : Finset Site) :
    (siteLaw q).real (fires A B) = atom q A B := by
  by_cases sub : B ⊆ A
  · rw [fires_pi _ _ sub,measureReal_def,siteLaw,
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      ENNReal.toReal_prod,atom,ite_eq_left sub]
    apply Finset.prod_congr rfl
    intro i _
    change (bernoulliMeasure true false q).real {decide (i ∈ B)} = _
    by_cases h : i ∈ B <;> simp [h]
  rw [fires_empty _ _ sub,measureReal_empty,atom,ite_eq_right sub]

def score (q : Bias) (A : Finset Site) (w : Config) (E : Set Config) (B : Finset Site) :=
  if deleted B w ∈ E then atom q A B else 0

theorem row_score (q : Bias) (A : Finset Site) (w : Config) (E : Set Config)
    (D : Finset (Finset Site)) :
    (siteLaw q).real {a | A.filter (fun i => a i = true) ∈ D ∧
        deleted (A.filter fun i => a i = true) w ∈ E} =
      ∑ B ∈ D, score q A w E B := by
  let G := fun B => if deleted B w ∈ E then fires A B else ∅
  have sub (B : Finset Site) : G B ⊆ fires A B := by unfold G;split <;> simp
  have eq : {a : Config | A.filter (fun i => a i = true) ∈ D ∧
        deleted (A.filter fun i => a i = true) w ∈ E} = ⋃ B ∈ D, G B := by
    ext a
    constructor
    · rintro ⟨hit,yes⟩
      exact mem_iUnion₂.mpr ⟨_,hit,by unfold G;rw [ite_eq_left yes];exact rfl⟩
    intro h
    obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp h
    have val : A.filter (fun i => a i = true) = B := sub _ h
    rw [Set.mem_ofPred,val]
    refine ⟨hB,?_⟩
    by_contra no
    simp [G,no] at h
  have off : Set.PairwiseDisjoint (D:Set (Finset Site)) G := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun a hi hj =>
      ne ((show A.filter (fun i => a i = true) = i from sub _ hi).symm.trans (sub _ hj))
  have meas (B : Finset Site) : MeasurableSet (G B) := by
    unfold G;split
    · exact measurable_fires _ _
    exact MeasurableSet.empty
  rw [eq,measureReal_biUnion_finset off (fun B _ => meas B)]
  exact Finset.sum_congr rfl fun B _ => by
    by_cases h : deleted B w ∈ E <;> simp [score,G,h,fires_price]

#print axioms row_score
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
