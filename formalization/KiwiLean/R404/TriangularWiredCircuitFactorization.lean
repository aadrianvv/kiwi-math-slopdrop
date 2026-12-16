import KiwiLean.R404.TriangularMultipointCutoff
import KiwiLean.R404.TriangularFreshTrialProbability

/-! R404 PROOF §3: an actual open circuit separates a general site
or disk source from the exterior target. An arbitrary whole-plane
walk admits an inward prefix and an exterior continuation. The
wired continuation reads only the strict exterior colors; the
circuit itself is forced open, not read there. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

namespace LatticeCycle

variable (C : LatticeCycle)

def filled (c : Site) : Set Site := C.inside c ∪ C.vertices

def strictExterior (c : Site) : Set Site := (C.filled c)ᶜ

def insideAttachment (c : Site) (A : Set Site) (ω : Config) : Prop :=
  ∃ x ∈ A, ∃ y ∈ C.vertices, Walk (openSites ω ∩ C.filled c) x y

def exteriorWiredSites (c : Site) (b : C.strictExterior c → Bool) : Set Site :=
  C.vertices ∪ localOpenSites (C.strictExterior c) b

def exteriorContinuation (c : Site) (F : Set Site) : Set (C.strictExterior c → Bool) :=
  {b | ∃ x ∈ C.vertices, ∃ y ∈ F, Walk (C.exteriorWiredSites c b) x y}

theorem measurableSet_exteriorContinuation (c : Site) (F : Set Site) :
    MeasurableSet (C.exteriorContinuation c F) := by
  have he : C.exteriorContinuation c F = ⋃ x : C.vertices, ⋃ y : F,
      {b | Walk (C.exteriorWiredSites c b) x.val y.val} := by
    ext b
    simp [exteriorContinuation]
  rw [he]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => measurableSet_walk ?_ _ _
  intro z
  have h : {b : C.strictExterior c → Bool | z ∈ C.exteriorWiredSites c b} =
      (if z ∈ C.vertices then univ else ∅) ∪
        ⋃ hz : z ∈ C.strictExterior c, {b | b ⟨z,hz⟩ = true} := by
    ext b
    by_cases hz : z ∈ C.vertices <;> simp [exteriorWiredSites,localOpenSites,hz]
  rw [h]
  exact (by split_ifs <;> simp : MeasurableSet _).union
    (MeasurableSet.iUnion fun h => (measurableSet_singleton true).preimage (measurable_pi_apply (⟨z,h⟩ : C.strictExterior c)))

end LatticeCycle

theorem Walk.prefix_before_first_circuit {C : LatticeCycle} {c : Site} {U : Set Site}
    {x y : Site} (h : Walk U x y) (hx : x ∈ C.inside c) (hy : y ∉ C.inside c) :
    ∃ z ∈ C.vertices, Walk (U ∩ C.filled c) x z := by
  obtain ⟨hxU,hp⟩ := h
  have hCases :
      (y ∈ C.inside c ∧ Walk (U ∩ C.filled c) x y) ∨ ∃ z ∈ C.vertices, Walk (U ∩ C.filled c) x z := by
    clear hy
    induction hp with
    | refl => exact Or.inl ⟨hx,Walk.refl ⟨hxU,Or.inl hx⟩⟩
    | @tail a b _ he ih =>
      rcases ih with ⟨ha,hwa⟩ | hearly
      · by_cases hb : b ∈ C.inside c
        · exact Or.inl ⟨hb,hwa.tail he.1 ⟨he.2,Or.inl hb⟩⟩
        · have hbC := C.adjacent_leave_inside ha he.1 hb
          exact Or.inr ⟨b,hbC,hwa.tail he.1 ⟨he.2,Or.inr hbC⟩⟩
      · exact Or.inr hearly
  exact hCases.resolve_left (fun h => hy h.1)

theorem Walk.suffix_after_last_circuit {C : LatticeCycle} {c : Site} {U : Set Site}
    {x y : Site} (h : Walk U x y) (hx : x ∈ C.inside c) (hy : y ∉ C.inside c) :
    ∃ z ∈ C.vertices, Walk (U ∩ (C.inside c)ᶜ) z y := by
  obtain ⟨hxU,hp⟩ := h
  induction hp with
  | refl => exact (hy hx).elim
  | @tail a b _ he ih =>
    by_cases ha : a ∈ C.inside c
    · exact ⟨b,C.adjacent_leave_inside ha he.1 hy,Walk.refl ⟨he.2,hy⟩⟩
    · obtain ⟨z,hz,hw⟩ := ih ha
      exact ⟨z,hz,hw.tail he.1 ⟨he.2,hy⟩⟩

namespace LatticeCycle

variable (C : LatticeCycle)

theorem openBetween_iff_joint_attachment_continuation {c : Site} {A F : Set Site}
    (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c)
    {ω : Config} (hOpen : C.vertices ⊆ openSites ω) :
    OpenBetween ω A F ↔ C.insideAttachment c A ω ∧
      readColors (C.strictExterior c) ω ∈ C.exteriorContinuation c F := by
  have hW : C.exteriorWiredSites c (readColors (C.strictExterior c) ω) =
      C.vertices ∪ (openSites ω ∩ C.strictExterior c) := by
    rw [exteriorWiredSites,localOpenSites_read]
  constructor
  · rintro ⟨x,hx,y,hy,hw⟩
    have hyI : y ∉ C.inside c := fun ht => hF hy (Or.inl ht)
    obtain ⟨u,hu,huW⟩ := hw.prefix_before_first_circuit (hA hx) hyI
    obtain ⟨v,hv,hvW⟩ := hw.suffix_after_last_circuit (hA hx) hyI
    refine ⟨⟨x,hx,u,hu,huW⟩,v,hv,y,hy,hvW.mono ?_⟩
    rw [hW]
    intro a ha
    by_cases haC : a ∈ C.vertices
    · exact Or.inl haC
    · exact Or.inr ⟨ha.1,fun h => h.elim ha.2 haC⟩
  · rintro ⟨⟨x,hx,u,hu,huW⟩,v,hv,y,hy,hvW⟩
    have hMid := (C.walk_vertices hu hv).mono hOpen
    have hExt : C.exteriorWiredSites c (readColors (C.strictExterior c) ω) ⊆ openSites ω := by
      rw [hW]
      exact union_subset hOpen inter_subset_left
    exact ⟨x,hx,y,hy,((huW.mono inter_subset_left).trans hMid).trans (hvW.mono hExt)⟩

end LatticeCycle

#print axioms Walk.prefix_before_first_circuit
#print axioms Walk.suffix_after_last_circuit
#print axioms LatticeCycle.openBetween_iff_joint_attachment_continuation

end KiwiLean.R404.Triangular
