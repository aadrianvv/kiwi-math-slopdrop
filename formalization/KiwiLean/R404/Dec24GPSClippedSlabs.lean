import KiwiLean.R404.Dec24GPSPolygonFrontier

/-! Continuity of clipped half-open affine boxes in physical Cartesian
coordinates. Slabs can have different normal directions: in particular an
axis-aligned small cell can be intersected with a window that is axis-aligned
only after passing to the triangular lattice's axial coordinates. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

theorem linearRead_sub (v z c : ℝ × ℝ) :
    linearRead v (z-c) = linearRead v z - linearRead v c := by
  simp only [linearRead,Prod.fst_sub,Prod.snd_sub]
  ring

theorem linearRead_neg_left (v z : ℝ × ℝ) : linearRead (-v) z = -linearRead v z := by
  simp only [linearRead,Prod.fst_neg,Prod.snd_neg]
  ring

def affineSlabs {ι : Type*} (normals : ι → ℝ × ℝ) (low high : ι → ℝ) (openUpper : ι → Bool) :
    Set (ℝ × ℝ) := {z | ∀ i, low i ≤ linearRead (normals i) z ∧
        (if openUpper i then linearRead (normals i) z < high i else linearRead (normals i) z ≤ high i)}

/-- In each slab the lower boundary is closed and the upper boundary is
independently open or closed. Its centre may be inside or outside the
slab, just not on a supporting line. -/
theorem rotation_invariant_area_slabs_frontier {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (area : Ω → FiniteMeasure (ℝ × ℝ))
    (ma : Measurable area) (c : ℝ × ℝ) (normals : ι → ℝ × ℝ) (low high : ι → ℝ)
    (openUpper : ι → Bool) (loff : ∀ i, linearRead (normals i) c ≠ low i)
    (hoff : ∀ i, linearRead (normals i) c ≠ high i)
    (hinv : ∀ n : ℕ, IdentDistrib (fun w => (area w).map (rotationAbout c n)) area ρ ρ) :
    ∀ᵐ w ∂ρ, (area w : Measure (ℝ × ℝ)) (frontier (affineSlabs normals low high openUpper)) = 0 := by
  let v (i : ι × Bool) := if i.2 then normals i.1 else -normals i.1
  let offset (i : ι × Bool) := if i.2 then high i.1-linearRead (normals i.1) c
                                else linearRead (normals i.1) c-low i.1
  let op (i : ι × Bool) := i.2 && openUpper i.1
  have off : ∀ j, offset j ≠ 0 := by
    rintro ⟨i,k⟩
    cases k
    · exact sub_ne_zero.mpr (loff i)
    · exact sub_ne_zero.mpr (hoff i).symm
  have h := rotation_invariant_area_polygon_frontier ρ area ma c v offset op off hinv
  have eqs : affineSlabs normals low high openUpper =
      ⋂ j, if op j then {z | linearRead (v j) (z-c) < offset j}
                   else {z | linearRead (v j) (z-c) ≤ offset j} := by
    ext z
    constructor
    · intro hz
      apply Set.mem_iInter.mpr
      rintro ⟨i,k⟩
      obtain ⟨li,ui⟩ := hz i
      cases k
      · change linearRead (-normals i) (z-c) ≤ linearRead (normals i) c - low i
        rw [linearRead_neg_left,linearRead_sub]
        linarith
      · cases q : openUpper i
        · simpa only [op,Bool.true_and,q,Bool.false_eq_true,ite_false,v,ite_true,offset,
            mem_ofPred_eq,linearRead_sub,sub_le_sub_iff_right] using
            (show linearRead (normals i) z ≤ high i from by simpa only [q,Bool.false_eq_true,ite_false] using ui)
        · simpa only [op,Bool.true_and,q,ite_true,v,offset,mem_ofPred_eq,linearRead_sub,sub_lt_sub_iff_right] using
            (show linearRead (normals i) z < high i from by simpa only [q,ite_true] using ui)
    · intro hz i
      have l := Set.mem_iInter.mp hz (i,false)
      have u := Set.mem_iInter.mp hz (i,true)
      constructor
      · change linearRead (-normals i) (z-c) ≤ linearRead (normals i) c - low i at l
        rw [linearRead_neg_left,linearRead_sub] at l
        linarith
      · cases q : openUpper i
        · simpa only [op,Bool.true_and,q,Bool.false_eq_true,ite_false,v,ite_true,offset,
            mem_ofPred_eq,linearRead_sub,sub_le_sub_iff_right] using u
        · simpa only [op,Bool.true_and,q,ite_true,v,offset,mem_ofPred_eq,linearRead_sub,sub_lt_sub_iff_right] using u
  simpa only [eqs] using h

#print axioms rotation_invariant_area_slabs_frontier
end KiwiLean.R404.UnmarkedArea
end
