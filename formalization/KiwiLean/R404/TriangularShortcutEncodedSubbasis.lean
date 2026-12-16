import KiwiLean.R404.TriangularShortcutCompactRealize
import KiwiLean.R404.TriangularCylinderHarris

/-! R404: locality and continuity of the actual discrete quad-state
encoding. Finite lattice support is proved for every fixed quad.
For the Schramm--Smirnov type subbasis, arbitrary hit unions of
these open cylinders stay open. -/

noncomputable section

open Set Metric MeasureTheory
open scoped Topology Classical

namespace KiwiLean.R404

theorem ShortcutQuad.isCompact_rectangle {X : Type*} [TopologicalSpace X] (Q : ShortcutQuad X) :
    IsCompact Q.rectangle := by
  have H : Q.rectangle = Q.chart.symm '' (Icc Q.left Q.right ×ˢ Icc (-Q.halfWidth) Q.halfWidth) := by
    ext x
    constructor
    · intro hx
      exact ⟨Q.chart x, ⟨⟨hx.1, hx.2.1⟩, abs_le.mp hx.2.2⟩, Q.chart.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change Q.left ≤ (Q.chart (Q.chart.symm y)).1 ∧
        (Q.chart (Q.chart.symm y)).1 ≤ Q.right ∧ |(Q.chart (Q.chart.symm y)).2| ≤ Q.halfWidth
      rw [Q.chart.apply_symm_apply]
      exact ⟨hy.1.1, hy.1.2, abs_le.mpr hy.2⟩
  rw [H]
  exact (isCompact_Icc.prod isCompact_Icc).image Q.chart.symm.continuous

namespace Triangular

def shortcutQuadReadWindow (R : ℝ) (Q : ShortcutQuad PhysicalPlane) : Set Site :=
  {z | (Q.rectangle ∩ equilateralVoronoiTile R z).Nonempty}

theorem finite_shortcutQuadReadWindow {R : ℝ} (hR : 0 < R) (Q : ShortcutQuad PhysicalPlane) :
    (shortcutQuadReadWindow R Q).Finite :=
  finite_equilateralVoronoiTiles_meeting hR Q.isCompact_rectangle

theorem shortcutQuadCrossed_reads (R : ℝ) (Q : ShortcutQuad PhysicalPlane) :
    ReadsColors (shortcutQuadReadWindow R Q) {ω | Q.crossedByCompact (openEquilateralTiles R ω)} := by
  intro ω ω' h
  have H (a b : Config) (hab : EqOn a b (shortcutQuadReadWindow R Q))
      (hQ : Q.crossedByCompact (openEquilateralTiles R a)) : Q.crossedByCompact (openEquilateralTiles R b) := by
    obtain ⟨K, hK, hCon, hKU, ha, hb⟩ := hQ
    refine ⟨K, hK, hCon, ?_, ha, hb⟩
    intro u hu
    obtain ⟨z, hz, hzTile⟩ := mem_iUnion₂.mp (hKU hu).2
    have hWin : z ∈ shortcutQuadReadWindow R Q := ⟨u, (hKU hu).1, hzTile⟩
    exact ⟨(hKU hu).1, mem_iUnion₂.mpr ⟨z, (hab hWin).symm.trans hz, hzTile⟩⟩
  exact ⟨H ω ω' h, H ω' ω h.symm⟩

private theorem ReadsColors.isOpen_cylinder {U : Set Site} {E : Set Config}
    (h : ReadsColors U E) (hU : U.Finite) : IsOpen E := by
  let _ : Finite U := hU.to_subtype
  let V (ω : Config) : Set Config := ⋂ z : U, (fun a : Config => a z.val) ⁻¹' ({ω z.val} : Set Bool)
  have he (ω : Config) : IsOpen (V ω) := isOpen_iInter_of_finite (fun z =>
    (isOpen_discrete _).preimage (continuous_apply z.val))
  have hEq : E = ⋃ ω : E, V ω.val := by
    ext ω
    constructor
    · intro hω
      exact mem_iUnion.mpr ⟨⟨ω, hω⟩, mem_iInter.mpr (fun _ => rfl)⟩
    · intro hω
      obtain ⟨a, ha⟩ := mem_iUnion.mp hω
      exact (h (ω := ω) (ω' := a.val) (fun z hz => mem_iInter.mp ha (⟨z, hz⟩ : U))).mpr a.prop
  rw [hEq]
  exact isOpen_iUnion (fun ω => he ω.val)

theorem isClopen_shortcutQuadCrossed {R : ℝ} (hR : 0 < R) (Q : ShortcutQuad PhysicalPlane) :
    IsClopen {ω : Config | Q.crossedByCompact (openEquilateralTiles R ω)} :=
  ⟨isOpen_compl_iff.mp ((shortcutQuadCrossed_reads R Q).compl.isOpen_cylinder
    (finite_shortcutQuadReadWindow hR Q)),
    (shortcutQuadCrossed_reads R Q).isOpen_cylinder (finite_shortcutQuadReadWindow hR Q)⟩

/-- Subbasic opens of the quad state, for a declared family of open
quad test collections. No measurability assumption on the encoding
or countability assumption on the test collections is used. -/
def shortcutQuadStateSubbasis {S : Type*} (crossed : S → Set (ShortcutQuad PhysicalPlane))
    (families : Set (Set (ShortcutQuad PhysicalPlane))) : Set (Set S) :=
  {U | (∃ Q, U = {y | Q ∉ crossed y}) ∨
    ∃ G ∈ families, U = {y | ∃ Q ∈ G, Q ∈ crossed y}}

/-- The subbasis supplies the two topological properties used by the
shortcut proof. For the quad topology, families with both marked sides
in fixed open regions are among the open quad test collections. -/
def ShortcutQuadTopology.of_generatedSubbasis {S : Type*} [tS : TopologicalSpace S]
    (crossed : S → Set (ShortcutQuad PhysicalPlane))
    (families : Set (Set (ShortcutQuad PhysicalPlane)))
    (hSubbasis : tS = TopologicalSpace.generateFrom (shortcutQuadStateSubbasis crossed families))
    (hEnds : ∀ U V : Set PhysicalPlane, IsOpen U → IsOpen V →
      {Q : ShortcutQuad PhysicalPlane | Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V} ∈ families) :
    ShortcutQuadTopology S := by
  refine ⟨crossed, ?_, ?_⟩
  · intro Q
    apply isOpen_compl_iff.mp
    change @IsOpen S tS {y | Q ∉ crossed y}
    rw [hSubbasis]
    exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨Q, rfl⟩)
  · intro U V hU hV
    change @IsOpen S tS {y | ∃ Q ∈ crossed y, Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V}
    rw [hSubbasis]
    refine TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨_, hEnds U V hU hV, ?_⟩)
    ext y
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨Q, hQ, h⟩ => ⟨Q, h, hQ⟩, fun ⟨Q, h, hQ⟩ => ⟨Q, hQ, h⟩⟩

theorem continuous_shortcutQuadEncoding {S : Type*} [tS : TopologicalSpace S]
    {D : ShortcutQuadTopology S} {families : Set (Set (ShortcutQuad PhysicalPlane))}
    (hSubbasis : tS = TopologicalSpace.generateFrom (shortcutQuadStateSubbasis D.crossed families))
    {R : ℝ} (hR : 0 < R) (F : Config → S) (realizes : ∀ ω, D.realizesCompact (F ω) R ω) :
    Continuous F := by
  rw [hSubbasis]
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨Q, rfl⟩ | ⟨G, _, rfl⟩)
  · have hEq : F ⁻¹' {y | Q ∉ D.crossed y} =
        {ω | Q.crossedByCompact (openEquilateralTiles R ω)}ᶜ := by
      ext ω
      exact not_congr (realizes ω Q)
    rw [hEq]
    exact (isClopen_shortcutQuadCrossed hR Q).1.isOpen_compl
  · have hEq : F ⁻¹' {y | ∃ Q ∈ G, Q ∈ D.crossed y} =
        ⋃ Q : G, {ω | Q.val.crossedByCompact (openEquilateralTiles R ω)} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, (realizes ω Q).mp h⟩,
        fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, (realizes ω Q).mpr h⟩⟩
    rw [hEq]
    exact isOpen_iUnion (fun Q => (isClopen_shortcutQuadCrossed hR Q.val).2)

def ShortcutCompactQuadStateEncoding.of_subbasis {S : Type*} [tS : TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {D : ShortcutQuadTopology S} {families : Set (Set (ShortcutQuad PhysicalPlane))}
    (hSubbasis : tS = TopologicalSpace.generateFrom (shortcutQuadStateSubbasis D.crossed families))
    (F : ℝ → Config → S) (realizes : ∀ R > (0 : ℝ), ∀ ω, D.realizesCompact (F R ω) R ω) :
    ShortcutCompactQuadStateEncoding D :=
  ⟨F, fun R hR => (continuous_shortcutQuadEncoding hSubbasis hR (F R) (realizes R hR)).measurable,
    realizes⟩

#print axioms isClopen_shortcutQuadCrossed
#print axioms ShortcutQuadTopology.of_generatedSubbasis
#print axioms continuous_shortcutQuadEncoding
#print axioms ShortcutCompactQuadStateEncoding.of_subbasis

end Triangular

end KiwiLean.R404
