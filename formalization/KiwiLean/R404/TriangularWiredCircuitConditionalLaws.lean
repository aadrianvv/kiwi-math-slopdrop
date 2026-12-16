import KiwiLean.R404.TriangularWiredCircuitFactorization

/-! R404: actual product-law factorization at a fixed open contour.
Once a source is connected to that contour, the outside marginal
conditioned on reaching the far target is the same for any inner
source and any still finer inner record. This proves the fresh
continuation law needed by the inside-out coupling, but not the
probability of matching the contour. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem map_cond_readColors_of_disjoint_blocks (p : Set.Icc (0 : ℝ) 1)
    {S T : Set Site} (hST : Disjoint S T) {B : Set (S → Bool)} {C : Set (T → Bool)}
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hPos : siteLaw p (readColors S ⁻¹' B ∩ readColors T ⁻¹' C) ≠ 0) :
    Measure.map (readColors T) ((siteLaw p)[|readColors S ⁻¹' B ∩ readColors T ⁻¹' C]) =
      (colorsOnLaw T p)[|C] := by
  let μ := siteLaw p
  let ν := colorsOnLaw T p
  let L := readColors S ⁻¹' B
  let R (D : Set (T → Bool)) := readColors T ⁻¹' D
  have hmS := (measurePreserving_readColors S p).measurable
  have hmT := measurePreserving_readColors T p
  have hInd := iIndepFun.indepFun_set S T hST (independent_site_bits p) (fun z => measurable_pi_apply z)
  have hFact (D : Set (T → Bool)) (hD : MeasurableSet D) : μ (L ∩ R D) = μ L * ν D := by
    calc
      _ = μ L * μ (R D) := hInd.meas_inter ⟨_,hB,rfl⟩ ⟨_,hD,rfl⟩
      _ = _ := by
        change μ L * μ (readColors T ⁻¹' D) = μ L * ν D
        rw [← Measure.map_apply hmT.measurable hD,hmT.map_eq]
  have hLC : MeasurableSet (L ∩ R C) := (hB.preimage hmS).inter (hC.preimage hmT.measurable)
  have hPos' : μ L * ν C ≠ 0 := (hFact C hC) ▸ hPos
  have hLeft : μ L ≠ 0 := (mul_ne_zero_iff.mp hPos').1
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply hmT.measurable hD,cond_apply hLC,cond_apply hC]
  change (μ (L ∩ R C))⁻¹ * μ ((L ∩ R C) ∩ R D) = (ν C)⁻¹ * ν (C ∩ D)
  rw [inter_assoc,← preimage_inter,hFact C hC,hFact (C ∩ D) (hC.inter hD)]
  rw [ENNReal.mul_inv (Or.inl hLeft) (Or.inl (measure_ne_top μ L))]
  calc
    _ = ((μ L)⁻¹ * μ L) * ((ν C)⁻¹ * ν (C ∩ D)) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hLeft (measure_ne_top μ L),one_mul]

namespace LatticeCycle

variable (C : LatticeCycle)

def wiredArmCondition (c : Site) (A F : Set Site) (I : Set (C.filled c → Bool)) : Set Config :=
  (readColors (C.filled c) ⁻¹' I ∩ {ω | C.vertices ⊆ openSites ω}) ∩ {ω | OpenBetween ω A F}

def insideRecordAttached (c : Site) (A : Set Site) (I : Set (C.filled c → Bool)) :
    Set (C.filled c → Bool) :=
  {b | b ∈ I ∧ C.vertices ⊆ localOpenSites (C.filled c) b ∧
    ∃ x ∈ A, ∃ y ∈ C.vertices, Walk (localOpenSites (C.filled c) b) x y}

theorem wiredArmCondition_eq_cylinder_inter {c : Site} {A F : Set Site}
    (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c) (I : Set (C.filled c → Bool)) :
    C.wiredArmCondition c A F I =
      readColors (C.filled c) ⁻¹' C.insideRecordAttached c A I ∩
        readColors (C.strictExterior c) ⁻¹' C.exteriorContinuation c F := by
  ext ω
  have hOp : C.vertices ⊆ localOpenSites (C.filled c) (readColors (C.filled c) ω) ↔
      C.vertices ⊆ openSites ω := by
    rw [localOpenSites_read]
    exact ⟨fun h => h.trans inter_subset_left,fun h _ hy => ⟨h hy,Or.inr hy⟩⟩
  constructor
  · intro h
    obtain ⟨⟨hi,hOpen⟩,hArm⟩ := h
    obtain ⟨hInner,hOuter⟩ := (C.openBetween_iff_joint_attachment_continuation hA hF hOpen).mp hArm
    refine ⟨⟨hi,hOp.mpr hOpen,?_⟩,hOuter⟩
    rw [localOpenSites_read]
    exact hInner
  · rintro ⟨⟨hi,hOpen,hInner⟩,hOuter⟩
    have hω := hOp.mp hOpen
    refine ⟨⟨hi,hω⟩,(C.openBetween_iff_joint_attachment_continuation hA hF hω).mpr ⟨?_,hOuter⟩⟩
    rw [localOpenSites_read] at hInner
    exact hInner

/-- After an actual inside record plus source-to-target conditioning
and an open contour, the exterior marginal is exactly the original
exterior product law conditioned on wired continuation from the
contour. The formula is independent of the inside source and record. -/
theorem conditional_exterior_law_of_open_circuit (p : Set.Icc (0 : ℝ) 1)
    {c : Site} {A F : Set Site} (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c)
    (hFin : (C.filled c).Finite) (I : Set (C.filled c → Bool))
    (hPos : siteLaw p (C.wiredArmCondition c A F I) ≠ 0) :
    Measure.map (readColors (C.strictExterior c)) ((siteLaw p)[|C.wiredArmCondition c A F I]) =
      (colorsOnLaw (C.strictExterior c) p)[|C.exteriorContinuation c F] := by
  rw [C.wiredArmCondition_eq_cylinder_inter hA hF I] at hPos ⊢
  let _ : Finite (C.filled c) := hFin.to_subtype
  exact map_cond_readColors_of_disjoint_blocks p disjoint_compl_right
    (Set.to_countable _).measurableSet (C.measurableSet_exteriorContinuation c F) hPos

end LatticeCycle

#print axioms map_cond_readColors_of_disjoint_blocks
#print axioms LatticeCycle.conditional_exterior_law_of_open_circuit

end KiwiLean.R404.Triangular
