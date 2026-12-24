import KiwiLean.R404.CutoffVoid

/-! # Inverting cell void probabilities under an arbitrary deterministic mask -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

theorem register_eq {M : ℕ} (r n : ℕ) {B : Finset Site} (_sub : B ⊆ labels M)
    (p : Config × Config) :
    p ∈ register M r n (labels M \ B) B ↔ markedCells M r n p = B := by
  constructor
  · intro h
    ext j
    constructor
    · intro hj
      by_contra out
      exact h.1 j (Finset.mem_sdiff.mpr ⟨marked_subset M r n _ hj,out⟩) hj
    intro hj
    exact not_not.mp (h.2 j hj)
  intro eq
  refine ⟨?_,?_⟩
  · intro j hj
    change j ∉ markedCells M r n p
    rw [eq]
    exact (Finset.mem_sdiff.mp hj).2
  intro j hj off
  exact off (eq ▸ hj)

theorem register_total (M r n : ℕ) {E : Set Config} (me : MeasurableSet E) (R : ℝ) :
    (pairMeasure R).real (coarse (whole M r) n r ⁻¹' E) =
      ∑ B ∈ (labels M).powerset,
        (pairMeasure R).real (pass B r E ∩ register M r n (labels M \ B) B) := by
  let G := fun B => pass B r E ∩ register M r n (labels M \ B) B
  have eq : coarse (whole M r) n r ⁻¹' E = ⋃ B ∈ (labels M).powerset, G B := by
    ext p
    constructor
    · intro h
      have sub := marked_subset M r n p
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_powerset.mpr sub,h,(register_eq r n sub p).mpr rfl⟩
    intro h
    obtain ⟨B,hB,yes,reg⟩ := mem_iUnion₂.mp h
    obtain rfl := (register_eq r n (Finset.mem_powerset.mp hB) p).mp reg
    exact yes
  have off : Set.PairwiseDisjoint ((labels M).powerset:Set (Finset Site)) G := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun p x y =>
      ne (((register_eq r n (Finset.mem_powerset.mp hi) p).mp x.2).symm.trans
        ((register_eq r n (Finset.mem_powerset.mp hj) p).mp y.2))
  rw [eq,measureReal_biUnion_finset off (fun _ _ => (pass_meas _ _ me).inter (register_meas ..))]

def registered (M : ℕ) (e γ : ℝ) (S : Finset Index) (t : ℝ) (B A D : Finset Site)
    (i : ℕ) : ℝ :=
  let R := meshRadius i
  let r := ⌊γ*R⌋₊
  (pairMeasure R).real
    (pass B r (simultaneous S t i) ∩ register M r (microRadius e R) A D)

theorem registered_sub (M : ℕ) (e γ : ℝ) (S : Finset Index) (t : ℝ) (B A D : Finset Site)
    (j : Site) (i : ℕ) :
    registered M e γ S t B A (insert j D) i =
      registered M e γ S t B A D i - registered M e γ S t B (insert j A) D i := by
  let R := meshRadius i
  let r := ⌊γ*R⌋₊
  let n := microRadius e R
  let X := pass B r (simultaneous S t i)
  let Y := X ∩ register M r n A D
  have left : X ∩ register M r n A (insert j D) = Y \ absent M r n j := by
    ext
    simp only [Y,register,Set.mem_sdiff,mem_inter_iff,mem_ofPred,Finset.forall_mem_insert]
    tauto
  have right : X ∩ register M r n (insert j A) D = Y ∩ absent M r n j := by
    ext
    simp only [Y,register,mem_inter_iff,mem_ofPred,Finset.forall_mem_insert]
    tauto
  change (pairMeasure R).real (X ∩ _) = (pairMeasure R).real Y - (pairMeasure R).real (X ∩ _)
  rw [left,right,eq_sub_iff_add_eq]
  exact measureReal_sdiff_add_inter (absent_meas ..)

theorem registered_limits (M : ℕ) (e γ : ℝ) (S : Finset Index) (t : ℝ) (B : Finset Site)
    (void : ∀ A ⊆ labels M, ∃ p, Tendsto (registered M e γ S t B A ∅) atTop (𝓝 p))
    (D : Finset Site) (sub : D ⊆ labels M) : ∀ A ⊆ labels M,
    ∃ p, Tendsto (registered M e γ S t B A D) atTop (𝓝 p) := by
  induction D using Finset.induction_on with
  | empty => exact void
  | @insert j D _ ih =>
    obtain ⟨hj,hD⟩ := Finset.insert_subset_iff.mp sub
    intro A hA
    obtain ⟨p,hp⟩ := ih hD A hA
    obtain ⟨q,hq⟩ := ih hD (insert j A) (Finset.insert_subset_iff.mpr ⟨hj,hA⟩)
    exact ⟨p-q,(hp.sub hq).congr (fun i => (registered_sub M e γ S t B A D j i).symm)⟩

theorem quadrature_limits (M : ℕ) (e γ : ℝ) (S : Finset Index) (t : ℝ)
    (void : ∀ B ⊆ labels M, ∀ A ⊆ labels M,
      ∃ p, Tendsto (registered M e γ S t B A ∅) atTop (𝓝 p)) :
    ∃ p, Tendsto (quadrature M e γ S t) atTop (𝓝 p) := by
  have vals (B : Finset Site) (hB : B ∈ (labels M).powerset) := by
    have sub := Finset.mem_powerset.mp hB
    exact registered_limits M e γ S t B (void B sub) B sub (labels M \ B)
      Finset.sdiff_subset
  choose! p hp using vals
  have h := tendsto_finsetSum _ hp
  refine ⟨_,(ENNReal.tendsto_ofReal h).congr fun i => ?_⟩
  simp only [quadrature,integral_eq _ _ _ (measurable_simultaneous S t i)]
  exact congrArg ENNReal.ofReal (register_total _ _ _ (measurable_simultaneous S t i) _).symm

#print axioms quadrature_limits
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
