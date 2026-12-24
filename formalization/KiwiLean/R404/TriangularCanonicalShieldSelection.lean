import KiwiLean.R404.TriangularShieldExteriorStable
import KiwiLean.R404.TriangularValidBoundedRecords
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R404.TriangularOuterFaceBridge

/-! R404 §8, construct the actual bounded-shield exterior record from
the canonical event. The annular selector uses the checked simple
outer face theorem; the only additional planar input is confinement
by the literal outer closed shield. -/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def ShieldConfinement (k l : ℕ) : Prop :=
  ∀ ω ∈ canonicalShieldEvent k l, originCluster ω ⊆ reservoirShieldRectangle k l

def selectCanonicalShieldMode (k l : ℕ) (ω : Config) : Option (ShieldMode k l) :=
  if h : ω ∈ canonicalShieldEvent k l then
    some (Classical.choose (ShieldMode.selected_exists_of_shieldEvent h))
  else none

theorem selectCanonicalShieldMode_spec {k l : ℕ} {ω : Config} {m : ShieldMode k l}
    (h : selectCanonicalShieldMode k l ω = some m) :
    ω ∈ canonicalShieldEvent k l ∧ m.Selected ω := by
  unfold selectCanonicalShieldMode at h
  split_ifs at h with hc
  · have hm := Option.some.inj h
    exact ⟨hc,hm ▸ Classical.choose_spec (ShieldMode.selected_exists_of_shieldEvent hc)⟩

theorem selectCanonicalShieldMode_eq_some_of {k l : ℕ} {ω : Config} {m : ShieldMode k l}
    (hE : ω ∈ canonicalShieldEvent k l) (hm : m.Selected ω) :
    selectCanonicalShieldMode k l ω = some m := by
  rw [selectCanonicalShieldMode,dite_eq_left hE]
  exact congrArg some (ShieldMode.selected_unique _
    (Classical.choose_spec (ShieldMode.selected_exists_of_shieldEvent hE)) hm)

theorem canonicalShieldEnvelope (k l : ℕ) (j : Fin k) :
    AnnularCandidate.ExteriorEnvelope (shieldCenter l ((j.val:ℤ)+1)) l :=
  AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary simpleOuterFaceBoundary

def canonicalShieldSelection {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hConfine : ShieldConfinement k l) :
    BoundedReservoirSelection (shieldExtent k l) (ShieldMode k l) where
  size _ := k
  layout m := m.layout hl
  seed := 0
  seed_visible m := (m.layout hl).origin_visible
  force := id
  force_local := by intro m ω ω' he; exact he
  force_hidden _ _ _ := fun _ _ => rfl
  select := selectCanonicalShieldMode k l
  stable := by
    intro ω ω' m hs hread
    obtain ⟨hE,hm⟩ := selectCanonicalShieldMode_spec hs
    exact selectCanonicalShieldMode_eq_some_of
      (m.shieldEvent_stable hm hk hl (canonicalShieldEnvelope k l) hE hread)
      (m.selected_stable hm hl (canonicalShieldEnvelope k l) hread)
  opened := fun h =>
    ShieldMode.boundariesOpen_of_selected _ (selectCanonicalShieldMode_spec h).2 hl
  bounded := by
    intro ω m hs x hx
    exact shieldRectangle_subset_extent k l (hConfine ω (selectCanonicalShieldMode_spec hs).1
      (mem_originCluster_iff_walk.mpr hx))
  finite_interior m j := (m j).finite_inside

theorem canonicalShieldSelection_successful {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hConfine : ShieldConfinement k l) :
    (canonicalShieldSelection hk hl hConfine).successful = canonicalShieldEvent k l := by
  ext ω
  constructor
  · rintro ⟨m,hm⟩
    exact (selectCanonicalShieldMode_spec hm).1
  · intro hm
    obtain ⟨m,hSel⟩ := ShieldMode.selected_exists_of_shieldEvent hm
    exact ⟨m,selectCanonicalShieldMode_eq_some_of hm hSel⟩

theorem canonicalShieldSelection_volume {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hConfine : ShieldConfinement k l) :
    (canonicalShieldSelection hk hl hConfine).volume = clusterVolume := by
  funext ω
  change {x | Walk (openSites ω) 0 x}.encard = (originCluster ω).encard
  congr 1
  ext x
  exact mem_originCluster_iff_walk.symm

abbrev CanonicalShieldCode {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hConfine : ShieldConfinement k l) :=
  (canonicalShieldSelection hk hl hConfine).ValidCode

/-- Literal finite exterior code, with actual iid site law and actual
finite cluster volume. The code only reads exterior colors. -/
def canonicalShieldPartition (p : Set.Icc (0:ℝ) 1) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hConfine : ShieldConfinement k l) :
    ReservoirPartition (siteLaw p) (canonicalShieldEvent k l) clusterVolume
      (CanonicalShieldCode hk hl hConfine) := by
  let X := canonicalShieldSelection hk hl hConfine
  let Q := X.validPartition p
  refine ⟨Q.record,Q.measurable_record,Q.disjoint_record,?_,Q.count,Q.exteriorMass,Q.hiddenMass,
    Q.measurable_hidden,?_,Q.independent_hidden⟩
  · change (⋃ q : X.ValidCode, X.record q.val) = _
    rw [X.valid_covers,canonicalShieldSelection_successful,canonicalShieldSelection_volume]
  · intro q ω h
    have H := Q.mass_add q ω h
    change (X.volume ω).toNat = _ at H
    simpa only [X,canonicalShieldSelection_volume] using H

theorem canonicalShieldPartition_event (p : Set.Icc (0:ℝ) 1) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hConfine : ShieldConfinement k l) :
    (⋃ q, (canonicalShieldPartition p hk hl hConfine).record q) = canonicalShieldEvent k l := by
  rw [(canonicalShieldPartition p hk hl hConfine).covers]
  ext ω
  constructor
  · exact And.left
  · intro h
    exact ⟨h,Set.encard_ne_top_iff.mpr
      ((reservoirShieldRectangle_finite k l).subset (hConfine ω h))⟩

private def canonicalShieldActiveEquiv {k l : ℕ} {hk : 0 < k} {hl : 0 < l}
    {hConfine : ShieldConfinement k l} (q : CanonicalShieldCode hk hl hConfine) :
    Fin k ≃ (canonicalShieldSelection hk hl hConfine).Active q.val := by
  let X := canonicalShieldSelection hk hl hConfine
  have hRec := X.complete_mem_record q
  have hMode := selectCanonicalShieldMode_spec (X.select_of_mem hRec)
  have hA := q.val.1.allAttached_of_shieldEvent hMode.2 hk hl (canonicalShieldEnvelope k l) hMode.1
  exact ⟨fun j => ⟨j,(X.active_iff_attached hRec j).mp (hA j)⟩,Subtype.val,
    fun _ => rfl,fun _ => Subtype.ext rfl⟩

/-- Reindex the ordinary reservoirs by the active index in the
record; here every selected circuit is attached. -/
def canonicalShieldIndex (p : Set.Icc (0:ℝ) 1) {k l : ℕ} {hk : 0 < k} {hl : 0 < l}
    {hConfine : ShieldConfinement k l} (q : CanonicalShieldCode hk hl hConfine) :
    Fin k ≃ Fin ((canonicalShieldPartition p hk hl hConfine).count q) :=
  (canonicalShieldActiveEquiv q).trans (Fintype.equivFin ((canonicalShieldSelection hk hl hConfine).Active q.val))

theorem canonicalShieldIndex_activeIndex (p : Set.Icc (0:ℝ) 1) {k l : ℕ} {hk : 0 < k} {hl : 0 < l}
    {hConfine : ShieldConfinement k l} (q : CanonicalShieldCode hk hl hConfine) (j : Fin k) :
    (canonicalShieldSelection hk hl hConfine).activeIndex q.val (canonicalShieldIndex p q j) = j := by
  let X := canonicalShieldSelection hk hl hConfine
  let e := Fintype.equivFin (X.Active q.val)
  change (e.symm (e (canonicalShieldActiveEquiv q j))).val = j
  exact congrArg Subtype.val (e.symm_apply_apply (canonicalShieldActiveEquiv q j))


theorem canonicalShieldPartition_conditional_wiredMassLaw (p : Set.Icc (0:ℝ) 1)
    {k l : ℕ} {hk : 0 < k} {hl : 0 < l} {hConfine : ShieldConfinement k l}
    (q : CanonicalShieldCode hk hl hConfine)
    (hp : siteLaw p ((canonicalShieldPartition p hk hl hConfine).record q) ≠ 0) (j : Fin k) :
    Measure.map ((canonicalShieldPartition p hk hl hConfine).hiddenMass q (canonicalShieldIndex p q j))
      (siteLaw p)[|(canonicalShieldPartition p hk hl hConfine).record q] =
        (q.val.1.layout hl).wiredMassLaw j p := by
  let X := canonicalShieldSelection hk hl hConfine
  have H := X.conditional_wiredMassLaw p hp (canonicalShieldIndex p q j)
  change _ = (q.val.1.layout hl).wiredMassLaw (X.activeIndex q.val (canonicalShieldIndex p q j)) p at H
  rwa [canonicalShieldIndex_activeIndex] at H

#print axioms canonicalShieldPartition
#print axioms canonicalShieldPartition_event
#print axioms canonicalShieldPartition_conditional_wiredMassLaw

end KiwiLean.R404.Triangular

