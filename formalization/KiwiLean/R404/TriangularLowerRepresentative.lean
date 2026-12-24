import KiwiLean.R404.TriangularFreshTrialConditioning

/-! R404: the literal fixed lower-representative event is read on and
below its crosscut. The disjoint fresh strips are entirely in its
upper component, so conditioning on this event leaves every fresh
strip product law unchanged. Existence and vertex disjointness of
the lower representatives require the crosscut-splicing argument
and are not claimed here. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

/-- A deterministic simple rectangle crossing, from left to right with
no intermediate touches of either vertical side. -/
structure RectangleCrossing (s : ℕ) where
  length : ℕ
  path : Fin (length+2) → Site
  simple : Function.Injective path
  left : (path 0).1 = (s : ℤ)
  right : (path (Fin.last (length+1))).1 = 2*(s : ℤ)
  inside : ∀ i, path i ∈ attachmentRectangle s
  sideOnly : ∀ i, (path i).1 = (s : ℤ) ∨ (path i).1 = 2*(s : ℤ) →
    i = 0 ∨ i = Fin.last (length+1)
  edge : ∀ i : Fin (length+1), adjacent (path i.castSucc) (path i.succ)

namespace RectangleCrossing

variable {s : ℕ}

instance : Countable (RectangleCrossing s) := by
  let f (r : RectangleCrossing s) := (⟨r.length,r.path⟩ : (n : ℕ) × (Fin (n+2) → Site))
  refine Function.Injective.countable (f := f) ?_
  intro r v he
  have hn := congrArg Sigma.fst he
  obtain ⟨n,u,hu₁,hu₂,hu₃,hu₄,hu₅,hu₆⟩ := r
  obtain ⟨m,w,hw₁,hw₂,hw₃,hw₄,hw₅,hw₆⟩ := v
  change n = m at hn
  subst m
  have hh : u = w := eq_of_heq ((Sigma.ext_iff.mp he).2)
  subst w
  rfl

variable (r : RectangleCrossing s)

def vertices : Set Site := Set.range r.path

def trace : Set Plane := finitePathTrace r.path

def exteriorBand (s : ℕ) : Set Plane :=
  {z | (s : ℝ) ≤ z.1 ∧ z.1 ≤ 2*(s : ℝ)}

def upperPlane : Set Plane :=
  {y | ∃ z : Plane, 3*(s : ℝ) < z.2 ∧ JoinedIn (exteriorBand s ∩ r.traceᶜ) y z}

def allOpen (ω : Config) : Prop := r.vertices ⊆ openSites ω

def lowerCompetitor (v : RectangleCrossing s) : Prop :=
  v.trace ≠ r.trace ∧ v.trace ⊆ r.upperPlaneᶜ ∧ (v.vertices ∩ r.vertices).Nonempty

def representativeEvent : Set Config :=
  {ω | r.allOpen ω ∧ ¬ ∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω}

theorem measurableSet_allOpen : MeasurableSet {ω | r.allOpen ω} := by
  have he : {ω | r.allOpen ω} = ⋂ i : Fin (r.length+2), {ω | ω (r.path i) = true} := by
    ext ω
    simp only [allOpen,vertices,Set.range_subset_iff,mem_ofPred_eq,mem_iInter,openSites]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton true).preimage (measurable_pi_apply (r.path i))

theorem measurableSet_representativeEvent : MeasurableSet r.representativeEvent := by
  have he : r.representativeEvent =
      {ω | r.allOpen ω} ∩ (⋃ v : {v : RectangleCrossing s // r.lowerCompetitor v},
        {ω | v.val.allOpen ω})ᶜ := by
    ext ω
    simp [representativeEvent]
  rw [he]
  exact r.measurableSet_allOpen.inter
    (MeasurableSet.iUnion fun v => v.val.measurableSet_allOpen).compl

def lowerSites : Set Site := {x | sitePoint x ∉ r.upperPlane}

theorem vertices_subset_lowerSites : r.vertices ⊆ r.lowerSites := by
  intro x hx hh
  obtain ⟨_,_,hj⟩ := hh
  exact hj.source_mem.2 (pathVertex_mem_finitePathTrace (Nat.succ_pos _) r.path hx)

theorem competitor_vertices_subset_lowerSites {v : RectangleCrossing s} (h : r.lowerCompetitor v) :
    v.vertices ⊆ r.lowerSites := by
  intro x hx
  exact h.2.1 (pathVertex_mem_finitePathTrace (Nat.succ_pos _) v.path hx)

theorem representative_iff_of_agrees_lower {ω ω' : Config} (h : Set.EqOn ω ω' r.lowerSites) :
    ω ∈ r.representativeEvent ↔ ω' ∈ r.representativeEvent := by
  have hh (v : RectangleCrossing s) (hv : v.vertices ⊆ r.lowerSites) :
      v.allOpen ω ↔ v.allOpen ω' := by
    constructor
    · intro ho x hx
      exact (h (hv hx)).symm.trans (ho hx)
    · intro ho x hx
      exact (h (hv hx)).trans (ho hx)
  change r.allOpen ω ∧ ¬ (∃ v, r.lowerCompetitor v ∧ v.allOpen ω) ↔ _
  rw [hh r r.vertices_subset_lowerSites]
  have he : (∃ v, r.lowerCompetitor v ∧ v.allOpen ω) ↔
      (∃ v, r.lowerCompetitor v ∧ v.allOpen ω') :=
    ⟨fun ⟨v,hv,ho⟩ => ⟨v,hv,(hh v (r.competitor_vertices_subset_lowerSites hv)).mp ho⟩,
      fun ⟨v,hv,ho⟩ => ⟨v,hv,(hh v (r.competitor_vertices_subset_lowerSites hv)).mpr ho⟩⟩
  rw [he]
  rfl

variable {t : ℕ} (C : StripColumns s t)

def freshMask (i : Fin C.size) : Set Site :=
  aboveCrossing r.path t (stripColumn t (C.index i)) (3*(s : ℝ))

theorem freshMask_disjoint (ht : 0 < t) :
    Pairwise (fun i j => Disjoint (r.freshMask C i) (r.freshMask C j)) := fun _ _ hij =>
  (StripColumns.pairwise_wideStrip C ht hij).mono (fun _ hx => mem_aboveCrossing_strip hx)
    (fun _ hx => mem_aboveCrossing_strip hx)

theorem widePlaneStrip_subset_band (ht : 0 < t) (hlarge : 480*t ≤ s) (i : Fin C.size) :
    widePlaneStrip t (stripColumn t (C.index i)) ⊆ exteriorBand s := by
  intro z hz
  have hz' : |z.1-(stripColumn t (C.index i) : ℝ)| ≤ 20*(t : ℝ) := hz
  obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
  have h₁ : 5*(s : ℝ) ≤ 4*(stripColumn t (C.index i) : ℝ) := by exact_mod_cast (C.middle i).1
  have h₂ : 4*(stripColumn t (C.index i) : ℝ) ≤ 7*(s : ℝ) := by exact_mod_cast (C.middle i).2
  have hh : 480*(t : ℝ) ≤ s := by exact_mod_cast hlarge
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  change (s : ℝ) ≤ z.1 ∧ z.1 ≤ 2*(s : ℝ)
  constructor <;> linarith

theorem lowerSites_subset_maskExterior (ht : 0 < t) (hlarge : 480*t ≤ s) :
    r.lowerSites ⊆ maskBlock (r.freshMask C) (none : Option (Fin C.size)) := by
  intro x hx i hi
  obtain ⟨y,hy,hpath⟩ := hi
  exact hx ⟨y,hy,hpath.mono (fun _ w => ⟨widePlaneStrip_subset_band C ht hlarge i w.1,w.2⟩)⟩

/-- The representative is a measurable test only on the complement of
the independent fresh above-strip blocks. -/
theorem exists_exteriorTrialRecord_eq_representative (ht : 0 < t) (hlarge : 480*t ≤ s) :
    ∃ T : Set (maskBlock (r.freshMask C) (none : Option (Fin C.size)) → Bool),
      MeasurableSet T ∧ exteriorTrialRecord (r.freshMask C) (r.freshMask_disjoint C ht) T =
        r.representativeEvent := by
  let D := r.freshMask C
  let complete (b : maskBlock D (none : Option (Fin C.size)) → Bool) : Config :=
    fun x => if hx : x ∈ maskBlock D (none : Option (Fin C.size)) then b ⟨x,hx⟩ else false
  let T := complete ⁻¹' r.representativeEvent
  have hc : Measurable complete := by
    apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ maskBlock D (none : Option (Fin C.size))
    · simp only [complete,dite_eq_left hx]
      exact measurable_pi_apply (⟨x,hx⟩ : maskBlock D (none : Option (Fin C.size)))
    · simp only [complete,dite_eq_right hx]
      exact measurable_const
  refine ⟨T,r.measurableSet_representativeEvent.preimage hc,?_⟩
  ext ω
  let b := (infiniteSiteDissection (maskEquiv D (r.freshMask_disjoint C ht)) ω).1
  have hh : Set.EqOn (complete b) ω r.lowerSites := by
    intro x hx
    have he := r.lowerSites_subset_maskExterior C ht hlarge hx
    change (if h : x ∈ maskBlock D (none : Option (Fin C.size)) then b ⟨x,h⟩ else false) = ω x
    rw [dite_eq_left he]
    rfl
  change (complete b ∈ r.representativeEvent ∧ _ ∈ (Set.univ : Set ((i : Fin C.size) →
    maskBlock D (some i) → Bool))) ↔ ω ∈ r.representativeEvent
  simpa only [mem_univ,and_true] using r.representative_iff_of_agrees_lower hh

end RectangleCrossing

#print axioms RectangleCrossing.exists_exteriorTrialRecord_eq_representative

end KiwiLean.R404.Triangular
