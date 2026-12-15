module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section

/-!
# A compact deck-representative criterion for covering maps

The map is only assumed to be a local homeomorphism. Compactness is
required modulo deck homeomorphisms, not on the whole preimage. On a
connected neighborhood, continuous inverse sections cannot cross:
local injectivity and the Hausdorff property give uniqueness.
-/

namespace KiwiLean.R400.CoveringFromCompactDeck

open Set Filter Function Topology
noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable {p : E → X}

private theorem section_image_open (hp : IsLocalHomeomorph p) {U W : Set X}
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {s : X → E} (cont : ContinuousOn s U) (inv : ∀ y ∈ U, p (s y) = y) :
    IsOpen (s '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨φ, hyφ, eqφ⟩ := hp (s y)
  let V := (U ∩ s ⁻¹' φ.source) ∩ W
  have openV : IsOpen V := (cont.isOpen_inter_preimage hU φ.open_source).inter hW
  have target : V ⊆ φ.target := by
    intro u hu
    have hm := φ.map_source hu.1.2
    rwa [← eqφ, inv u hu.1.1] at hm
  refine mem_nhds_iff.mpr ⟨φ.symm '' V, ?_, φ.isOpen_image_symm_of_subset_target openV target, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have image : φ (s u) = u := by rw [← eqφ, inv u hu.1.1]
    exact ⟨u, hu.2, ((congrArg φ.symm image.symm).trans (φ.left_inv hu.1.2)).symm⟩
  · have image : φ (s y) = y := by rw [← eqφ, inv y (hWU hy)]
    exact ⟨y, ⟨⟨hWU hy, hyφ⟩, hy⟩, (congrArg φ.symm image.symm).trans (φ.left_inv hyφ)⟩

variable [T2Space E]

private theorem evenlyCovered_of_sections (hp : IsLocalHomeomorph p)
    {x : X} {U : Set X} (hxU : x ∈ U) (openU : IsOpen U) (connU : IsPreconnected U)
    (sectionExists : ∀ e : E, p e ∈ U → ∃ s : X → E,
      ContinuousOn s U ∧ (∀ y ∈ U, p (s y) = y) ∧ s (p e) = e) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  classical
  let I := p ⁻¹' {x}
  have de : DiscreteTopology I :=
    (IsDiscrete.of_openPartialHomeomorph p subset_rfl fun e _ => by
      obtain ⟨φ, hφ, h⟩ := hp e
      exact ⟨φ, hφ, h.symm⟩).1
  choose s scont sinv sb using fun e : I =>
    sectionExists e (show p e ∈ U by rw [show p e = x from e.2]; exact hxU)
  have center (e : I) : s e x = (e : E) := by
    have h := sb e
    rwa [show p e = x from e.2] at h
  let sheet (e : I) := s e '' U
  have exhaust : p ⁻¹' U ⊆ ⋃ e : I, sheet e := by
    intro e he
    obtain ⟨t, tc, ti, te⟩ := sectionExists e he
    let c : I := ⟨t x, ti x hxU⟩
    have agree : EqOn t (s c) U :=
      (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective connU tc (scont c)
        (fun y hy => (ti y hy).trans (sinv c y hy).symm) hxU (center c).symm
    exact mem_iUnion.mpr ⟨c, p e, he, (agree he).symm.trans te⟩
  cases isEmpty_or_nonempty I with
  | inl eI =>
    let _ := eI
    apply IsEvenlyCovered.of_preimage_eq_empty I (openU.mem_nhds hxU)
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨c, _⟩ := mem_iUnion.mp (exhaust he)
    exact isEmptyElim c
  | inr nI =>
    let _ := nI
    have : Nonempty E := ⟨Classical.arbitrary I⟩
    have open_iff (i : I) {W : Set X} (hWU : W ⊆ U) :
        IsOpen W ↔ IsOpen (p ⁻¹' W ∩ sheet i) := by
      have img : s i '' W = p ⁻¹' W ∩ sheet i := by
        ext e
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨by rw [mem_preimage, sinv i y (hWU hy)]; exact hy,
            mem_image_of_mem _ (hWU hy)⟩
        · rintro ⟨he, y, hy, rfl⟩
          exact ⟨y, by rwa [mem_preimage, sinv i y hy] at he, rfl⟩
      constructor
      · intro hw
        rw [← img]
        exact section_image_open hp openU hw hWU (scont i) (sinv i)
      · intro hw
        have wImage : p '' (p ⁻¹' W ∩ sheet i) = W := by
          apply subset_antisymm
          · rintro _ ⟨e, he, rfl⟩
            exact he.1
          · intro y hy
            exact ⟨s i y, ⟨by rw [mem_preimage, sinv i y (hWU hy)]; exact hy,
              mem_image_of_mem _ (hWU hy)⟩, sinv i y (hWU hy)⟩
        rw [← wImage]
        exact hp.isOpenMap _ hw
    have inject (i : I) : (sheet i).InjOn p := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ eq
      rw [sinv i y hy, sinv i z hz] at eq
      rw [eq]
    have surj (i : I) : (sheet i).SurjOn p U :=
      fun y hy => ⟨s i y, mem_image_of_mem _ hy, sinv i y hy⟩
    have disj : Pairwise (Disjoint on sheet) := by
      intro i j diff
      apply disjoint_left.mpr
      intro a hai haj
      rcases hai with ⟨y, hy, yi⟩
      rcases haj with ⟨z, hz, zj⟩
      have yz : y = z := by rw [← sinv i y hy, ← sinv j z hz, yi, zj]
      have eq : EqOn (s i) (s j) U :=
        (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective connU (scont i) (scont j)
          (fun u hu => (sinv i u hu).trans (sinv j u hu).symm) hy (yi.trans (zj.symm.trans (congrArg (s j) yz.symm)))
      exact diff (Subtype.ext ((center i).symm.trans ((eq hxU).trans (center j))))
    exact .of_trivialization (t := IsOpen.trivializationDiscrete sheet U openU open_iff inject surj
      disj exhaust) hxU

variable [T2Space X]

/-- Compactness modulo covering transformations suffices to promote a
local homeomorphism to a covering. The source need not be proper. -/
theorem isCoveringMap_of_compact_deck_representatives
    [WeaklyLocallyCompactSpace X] [LocallyConnectedSpace X]
    (hp : IsLocalHomeomorph p)
    (compactDeck : ∀ K : Set X, IsCompact K →
      ∃ C : Set E, IsCompact C ∧ ∀ e : E, p e ∈ K →
        ∃ h : E ≃ₜ E, (∀ z, p (h z) = p z) ∧ h e ∈ C) :
    IsCoveringMap p := by
  classical
  intro x
  obtain ⟨K, cK, nK⟩ := exists_compact_mem_nhds x
  obtain ⟨C, cC, representatives⟩ := compactDeck K cK
  let R := C ∩ p ⁻¹' {x}
  have cR : IsCompact R := cC.inter_right (isClosed_singleton.preimage hp.continuous)
  have fR : R.Finite := cR.finite (IsDiscrete.of_openPartialHomeomorph p inter_subset_right
    fun e _ => by obtain ⟨φ, hh, eq⟩ := hp e; exact ⟨φ, hh, eq.symm⟩)
  have : Finite R := fR
  choose φ hφ eqφ using fun e : R => hp e
  let good := ⋃ e : R, (φ e).source
  have openGood : IsOpen good := isOpen_iUnion (fun e => (φ e).open_source)
  have compactBad : IsCompact (C \ good) := cC.diff openGood
  have avoid : x ∉ p '' (C \ good) := by
    rintro ⟨e, he, hx⟩
    let r : R := ⟨e, he.1, hx⟩
    exact he.2 (mem_iUnion.mpr ⟨r, hφ r⟩)
  have common : (⋂ e : R, (φ e).target) ∈ 𝓝 x := by
    apply Filter.iInter_mem.mpr
    intro e
    apply (φ e).open_target.mem_nhds
    have he := (φ e).map_source (hφ e)
    rwa [← eqφ e, show p e = x from e.2.2] at he
  have nh : (K ∩ (p '' (C \ good))ᶜ) ∩ (⋂ e : R, (φ e).target) ∈ 𝓝 x :=
    inter_mem (inter_mem nK ((compactBad.image hp.continuous).isClosed.isOpen_compl.mem_nhds avoid))
      common
  obtain ⟨O, hO, oO, xO⟩ := mem_nhds_iff.mp nh
  let U := connectedComponentIn O x
  have xU : x ∈ U := mem_connectedComponentIn xO
  have openU : IsOpen U := oO.connectedComponentIn
  have connU : IsPreconnected U := isPreconnected_connectedComponentIn
  have hU := (connectedComponentIn_subset O x).trans hO
  apply evenlyCovered_of_sections hp xU openU connU
  intro e he
  obtain ⟨h, fixed, hC⟩ := representatives e (hU he).1.1
  have pe : p (h e) = p e := fixed e
  have hgood : h e ∈ good := by
    by_contra hbad
    exact (hU he).1.2 ⟨h e, ⟨hC, hbad⟩, pe⟩
  obtain ⟨r, hr⟩ := mem_iUnion.mp hgood
  have target : U ⊆ (φ r).target := fun y hy => mem_iInter.mp (hU hy).2 r
  let s : X → E := fun y => h.symm ((φ r).symm y)
  have fixedInv (z : E) : p (h.symm z) = p z := by
    have hz := fixed (h.symm z)
    rw [h.apply_symm_apply] at hz
    exact hz.symm
  refine ⟨s, h.symm.continuous.comp_continuousOn ((φ r).symm.continuousOn.mono target),
    fun y hy => ?_, ?_⟩
  · change p (h.symm ((φ r).symm y)) = y
    rw [fixedInv, eqφ r, (φ r).right_inv (target hy)]
  · change h.symm ((φ r).symm (p e)) = e
    rw [← pe, eqφ r, (φ r).left_inv hr, h.symm_apply_apply]

end
end KiwiLean.R400.CoveringFromCompactDeck
