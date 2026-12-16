import KiwiLean.R404.TriangularInsideOutTrialCoupling
import KiwiLean.R404.TriangularFreshInwardSearch
import KiwiLean.R398.OuterSearchMixture

/-! R404: finite labels of the actual inward search, exact
conditioning after search, and the next deterministic box-record
marginals. Existing Kiwi Atomwise/RecordStep handles the finite
measure algebra; this file supplies the actual site-law events. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter KiwiLean.R398
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def successfulInwardLabels (c : Site) (u L : ℕ) :=
  {C : LatticeCycle | ∃ ω, inwardCircuitSearch c u L ω = some C}

private def fillColorPattern {S : Set Site} (b : S → Bool) : Config :=
  fun x => if h : x ∈ S then b ⟨x,h⟩ else false

private theorem agrees_fillColorPattern {S : Set Site} (ω : Config) :
    Set.EqOn ω (fillColorPattern (readColors S ω)) S := fun x hx => by
  simp [fillColorPattern,readColors,hx]

instance finite_successfulInwardLabels (c : Site) (u L : ℕ) : Finite (successfulInwardLabels c u L) := by
  let S := boxAround c (L+1)
  let _ : Finite S := (finite_boxAround c (L+1)).to_subtype
  let φ : (S → Bool) → Option LatticeCycle := fun b => inwardCircuitSearch c u L (fillColorPattern b)
  refine ((Set.Finite.preimage (f := @Option.some LatticeCycle)
    (show Function.Injective (@Option.some LatticeCycle) from fun _ _ h => Option.some.inj h).injOn (Set.finite_range φ)).subset ?_).to_subtype
  intro C hC
  obtain ⟨ω,hω⟩ := hC
  exact ⟨readColors S ω,(inwardCircuitSearch_agrees_on_box (u := u) (ω := ω)
    (agrees_fillColorPattern ω)).symm.trans hω⟩

def successfulInwardLabelEvent {c : Site} {u L : ℕ} (C : successfulInwardLabels c u L) : Set Config :=
  {ω | inwardCircuitSearch c u L ω = some C.val}

theorem measurableSet_successfulInwardLabelEvent {c : Site} {u L : ℕ} (C : successfulInwardLabels c u L) :
    MeasurableSet (successfulInwardLabelEvent C) :=
  (inwardCircuitSearch_readsColors_label c u L (some C.val)).measurableSet (finite_boxAround c (L+1))

theorem disjoint_successfulInwardLabelEvent {c : Site} {u L : ℕ} :
    Pairwise (Function.onFun Disjoint (successfulInwardLabelEvent (c := c) (u := u) (L := L))) := by
  intro a b h
  exact Set.disjoint_left.mpr fun _ ha hb => h (Subtype.ext (Option.some.inj (ha.symm.trans hb)))

theorem iUnion_successfulInwardLabelEvent (c : Site) (u L : ℕ) :
    (⋃ C : successfulInwardLabels c u L, successfulInwardLabelEvent C) =
      {ω | ∃ C, inwardCircuitSearch c u L ω = some C} := by
  ext ω
  constructor
  · intro h
    obtain ⟨C,hC⟩ := mem_iUnion.mp h
    exact ⟨C.val,hC⟩
  · rintro ⟨C,hC⟩
    exact mem_iUnion.mpr ⟨⟨C,ω,hC⟩,hC⟩

theorem colorRecordAtom_constant_of_reads {S T : Set Site} {E : Set Config}
    (hE : ReadsColors S E) (hST : S ⊆ T) : AtomConstant (colorRecordAtom T) E := by
  intro β
  by_cases hb : ∃ ω ∈ colorRecordAtom T β, ω ∈ E
  · obtain ⟨ω,hω,hEω⟩ := hb
    refine Or.inl (fun ν hν => (hE (show Set.EqOn ω ν S from fun x hx => ?_)).mp hEω)
    exact ((mem_colorRecordAtom_iff.mp hω) ⟨x,hST hx⟩).trans
      ((mem_colorRecordAtom_iff.mp hν) ⟨x,hST hx⟩).symm
  · exact Or.inr (Set.disjoint_left.mpr (fun ω hω hEω => hb ⟨ω,hω,hEω⟩))

theorem readsColors_eq_fill_preimage {S : Set Site} {E : Set Config} (h : ReadsColors S E) :
    E = readColors S ⁻¹' (fillColorPattern ⁻¹' E) := by
  ext ω
  exact h (agrees_fillColorPattern ω)

/-- A successful search label plus the earlier finite inner record
becomes a literal interior record of the selected open search
contour. The event identity holds before any probability estimate. -/
theorem exists_wiredArmCondition_of_search_label {c : Site} {u L : ℕ} (hu : u ≤ L)
    {A F S : Set Site} (hA : A ⊆ boxAround c u) (hS : S ⊆ boxAround c u)
    (b : S → Bool) (C : successfulInwardLabels c u L) :
    A ⊆ C.val.inside c ∧ C.val.filled c ⊆ boxAround c (L+1) ∧
    ∃ I : Set (C.val.filled c → Bool),
      ({ω | OpenBetween ω A F} ∩ colorRecordAtom S b) ∩ successfulInwardLabelEvent C =
        C.val.wiredArmCondition c A F I := by
  obtain ⟨ω,hω⟩ := C.property
  obtain ⟨_,hg⟩ := inwardCircuitSearch_some_spec hω
  have hInside : boxAround c u ⊆ C.val.inside c :=
    (innerBox_subset_localWiredClosed hu ω).trans hg.2.2.1
  have hOld : S ⊆ C.val.filled c := fun x hx => Or.inl (hInside (hS hx))
  have hReads : ReadsColors (C.val.filled c) (colorRecordAtom S b ∩ successfulInwardLabelEvent C) :=
    ((readsColors_colorRecordAtom S b).inter (inwardCircuitSearch_some_readsColors hu C.val)).mono
      (union_subset hOld Subset.rfl)
  let I : Set (C.val.filled c → Bool) := fillColorPattern ⁻¹' (colorRecordAtom S b ∩ successfulInwardLabelEvent C)
  have he : colorRecordAtom S b ∩ successfulInwardLabelEvent C = readColors (C.val.filled c) ⁻¹' I :=
    readsColors_eq_fill_preimage hReads
  refine ⟨hA.trans hInside,inwardCircuitSearch_contour_filled_subset hω,I,?_⟩
  ext ν
  constructor
  · rintro ⟨⟨hArm,hOld⟩,hLabel⟩
    exact ⟨⟨he ▸ (show ν ∈ colorRecordAtom S b ∩ successfulInwardLabelEvent C from ⟨hOld,hLabel⟩),
      inwardCircuitSearch_contour_open hLabel⟩,hArm⟩
  · rintro ⟨⟨hI,_⟩,hArm⟩
    have hh : ν ∈ colorRecordAtom S b ∩ successfulInwardLabelEvent C := he.symm ▸ hI
    exact ⟨⟨hArm,hh.1⟩,hh.2⟩

/-- All further exact finite records made after an actual prior
color record remain the original law conditioned on the same arm
and the enlarged record, rather than a new biased interior law. -/
def InsideRecordLaw (p : Set.Icc (0 : ℝ) 1) (A : Set Config) (c : Site) (u : ℕ)
    (μ : Measure Config) : Prop :=
  ∃ b : boxAround c u → Bool, siteLaw p (A ∩ colorRecordAtom (boxAround c u) b) ≠ 0 ∧
    μ = (siteLaw p)[|A ∩ colorRecordAtom (boxAround c u) b]

theorem insideRecordLaw_refine (p : Set.Icc (0 : ℝ) 1) {A : Set Config} (hA : MeasurableSet A)
    {c : Site} {u v : ℕ} (huv : u ≤ v) {μ : Measure Config} (hμ : InsideRecordLaw p A c u μ)
    (d : boxAround c v → Bool) (hD : μ (colorRecordAtom (boxAround c v) d) ≠ 0) :
    InsideRecordLaw p A c v (μ[|colorRecordAtom (boxAround c v) d]) := by
  obtain ⟨b,hb,rfl⟩ := hμ
  let E := colorRecordAtom (boxAround c u) b
  let F := colorRecordAtom (boxAround c v) d
  have hEF : E ∩ F = F := by
    have hs : boxAround c u ⊆ boxAround c v := fun _ h => (show latticeDist c _ ≤ u from h).trans huv
    rcases (colorRecordAtom_constant_of_reads (readsColors_colorRecordAtom _ b) hs) d with hh | hh
    · exact inter_eq_right.mpr hh
    · have hEmpty : E∩F = ∅ := disjoint_iff_inter_eq_empty.mp hh.symm
      exfalso
      apply hD
      rw [cond_apply (hA.inter (measurableSet_colorRecordAtom _ b)),inter_assoc]
      change _ * siteLaw p (A∩(E∩F)) = 0
      rw [hEmpty,inter_empty,measure_empty,mul_zero]
  have hEq : (A∩E)∩F = A∩F := by rw [inter_assoc,hEF]
  have hMeF := measurableSet_colorRecordAtom (boxAround c v) d
  have hMeE := hA.inter (measurableSet_colorRecordAtom (boxAround c u) b)
  have hp : siteLaw p (A∩F) ≠ 0 := by
    rw [cond_apply hMeE,hEq] at hD
    exact (mul_ne_zero_iff.mp hD).2
  exact ⟨d,hp,by rw [cond_cond_eq_cond_inter hMeE hMeF,hEq]⟩

theorem insideRecordLaw_residual_mixture (p : Set.Icc (0 : ℝ) 1) {A : Set Config}
    (hA : MeasurableSet A) {c : Site} {u v : ℕ} (huv : u ≤ v)
    {μ : Measure Config} [IsFiniteMeasure μ] (hμ : InsideRecordLaw p A c u μ)
    (Δ : Measure Config) (hΔ : Δ ≤ μ)
    (hAtom : Atomwise μ (colorRecordAtom (boxAround c v)) Δ) :
    ∃ N : RecordMixture (InsideRecordLaw p A c v), Δ + N.combine = μ := by
  let V := boxAround c v
  let _ : Fintype V := (finite_boxAround c v).fintype
  let _ : Fintype (V → Bool) := Fintype.ofFinite _
  let B := colorRecordAtom V
  let w (a : V → Bool) := μ (B a) - Δ (B a)
  have hNZ (a : V → Bool) (ha : w a ≠ 0) : μ (B a) ≠ 0 := fun h => ha (by simp [w,h])
  let N : RecordMixture (InsideRecordLaw p A c v) :=
    ⟨V → Bool,inferInstance,w,fun a => μ[|B a],fun a ha => cond_isProbabilityMeasure (hNZ a ha),
      fun a ha => insideRecordLaw_refine p hA huv hμ a (hNZ a ha)⟩
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))
  have hAll : (⋃ a, B a) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨readColors V ω,rfl⟩
  exact ⟨N,atomwise_residual (fun a => measurableSet_colorRecordAtom V a) hd hAll hAtom hΔ⟩

#print axioms exists_wiredArmCondition_of_search_label
#print axioms insideRecordLaw_residual_mixture

end KiwiLean.R404.Triangular
