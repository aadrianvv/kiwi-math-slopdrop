import KiwiLean.R404.TriangularReservoirShell
import KiwiLean.R404.TriangularHiddenMasks

/-! R404: turn a finite exterior-stable circuit selection into the
actual finite-shell exterior record partition. In FISHER §4 the
outermost-circuit construction must supply the geometric certificates
and show stability. This module does not take a record partition,
hidden independence, or the volume identity as hypotheses. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

/-- The selected mode describes only a finite arrangement of geometric
reservoirs (use zero reservoirs for complete failure). Stability is
the outside-reading property: matching visible colors in B_(2r)
preserves selection, even if every concealed bit is changed. -/
structure ReservoirExploration (r : ℕ) (M : Type*) where
  size : M → ℕ
  layout : (m : M) → ReservoirGeometry (Fin (size m))
  select : Config → M
  stable : ∀ ω ω', Set.EqOn ω ω' ((layout (select ω)).visibleBox (2*r)) →
    select ω' = select ω
  opened : ∀ ω, (layout (select ω)).BoundariesOpen ω
  finite_interior : ∀ m i, ((layout m).interior i).Finite
  visible_layers : ∀ m x, siteRadius x = r ∨ siteRadius x = 2*r →
    x ∈ (layout m).exterior

namespace ReservoirExploration

variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

/-- A finite exterior code, not a conditioning on an infinite
configuration. Its type changes with the selected mask. -/
abbrev Code := (m : M) × ((X.layout m).visibleBox (2*r) → Bool)

instance [Fintype M] : Fintype X.Code := by
  letI (m : M) : Fintype ((X.layout m).visibleBox (2*r)) :=
    ((X.layout m).finite_visibleBox (2*r)).fintype
  unfold Code
  infer_instance

abbrev layoutOf (q : X.Code) := X.layout q.1

def read (ω : Config) : X.Code :=
  ⟨X.select ω, fun z => ω z.val⟩

/-- Canonical completion used only to compute visible statistics. Hidden
bits are set to false in this representative, not in the probability law. -/
def complete (q : X.Code) : Config := fun x =>
  if h : x ∈ (X.layoutOf q).visibleBox (2*r) then q.2 ⟨x,h⟩ else false

theorem complete_apply (q : X.Code) (x : (X.layoutOf q).visibleBox (2*r)) :
    X.complete q x.val = q.2 x := by simp [complete,x.property]

def Valid (q : X.Code) : Prop :=
  X.select (X.complete q) = q.1 ∧ X.complete q ∈ radialShell clusterRadius (r : ℝ)

def localRead (q : X.Code) (ω : Config) := fun z : (X.layoutOf q).visibleBox (2*r) => ω z.val

def record (q : X.Code) : Set Config :=
  if X.Valid q then {ω | X.localRead q ω = q.2} else ∅

theorem localRead_eq_iff_agrees {q : X.Code} {ω : Config} :
    X.localRead q ω = q.2 ↔ Set.EqOn ω (X.complete q) ((X.layoutOf q).visibleBox (2*r)) := by
  constructor
  · intro h x hx
    simpa only [localRead, X.complete_apply q ⟨x,hx⟩] using congrFun h ⟨x,hx⟩
  · intro h
    funext x
    simpa only [localRead, X.complete_apply q x] using h x.property

theorem measurable_localRead (q : X.Code) : Measurable (X.localRead q) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_record (q : X.Code) : MeasurableSet (X.record q) := by
  unfold record
  split_ifs
  · exact (measurableSet_singleton q.2).preimage (X.measurable_localRead q)
  · exact MeasurableSet.empty

theorem valid_and_agrees_of_mem {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    X.Valid q ∧ Set.EqOn ω (X.complete q) ((X.layoutOf q).visibleBox (2*r)) := by
  unfold record at h
  split_ifs at h with hv
  · exact ⟨hv,X.localRead_eq_iff_agrees.mp h⟩
  · exact (Set.notMem_empty _ h).elim

theorem select_of_mem {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    X.select ω = q.1 := by
  obtain ⟨hv,he⟩ := X.valid_and_agrees_of_mem h
  have he' : Set.EqOn (X.complete q) ω
      ((X.layout (X.select (X.complete q))).visibleBox (2*r)) := by
    rw [hv.1]
    exact fun _ hx => (he hx).symm
  exact (X.stable _ _ he').trans hv.1

theorem read_of_mem {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    X.read ω = q := by
  have hs := X.select_of_mem h
  have hh := X.localRead_eq_iff_agrees.mpr (X.valid_and_agrees_of_mem h).2
  obtain ⟨m,code⟩ := q
  exact Sigma.ext hs (by
    change HEq (fun z : (X.layout (X.select ω)).visibleBox (2*r) => ω z.val) code
    rcases hs with rfl
    exact heq_of_eq hh)

theorem disjoint_record : Pairwise (Disjoint on X.record) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro ω hu hv
  exact huv ((X.read_of_mem hu).symm.trans (X.read_of_mem hv))

theorem shell_of_mem (hr : 0 < r) {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    ω ∈ radialShell clusterRadius (r : ℝ) := by
  obtain ⟨hv,he⟩ := X.valid_and_agrees_of_mem h
  have ho : (X.layoutOf q).BoundariesOpen ω := by
    change (X.layout q.1).BoundariesOpen ω
    rw [← X.select_of_mem h]
    exact X.opened ω
  have ho' : (X.layoutOf q).BoundariesOpen (X.complete q) := by
    change (X.layout q.1).BoundariesOpen (X.complete q)
    rw [← hv.1]
    exact X.opened _
  exact ((X.layoutOf q).shell_iff_of_agrees hr he ho ho'
    (fun x hx => X.visible_layers q.1 x (Or.inl hx))
    (fun x hx => X.visible_layers q.1 x (Or.inr hx))).mpr hv.2

theorem mem_record_read (hr : 0 < r) {ω : Config} (h : ω ∈ radialShell clusterRadius (r : ℝ)) :
    ω ∈ X.record (X.read ω) := by
  let q := X.read ω
  have hread : X.localRead q ω = q.2 := rfl
  have he := X.localRead_eq_iff_agrees.mp hread
  have hs : X.select (X.complete q) = q.1 := X.stable _ _ he
  have ho : (X.layoutOf q).BoundariesOpen ω := X.opened ω
  have ho' : (X.layoutOf q).BoundariesOpen (X.complete q) := by
    change (X.layout q.1).BoundariesOpen (X.complete q)
    rw [← hs]
    exact X.opened _
  have hc := ((X.layoutOf q).shell_iff_of_agrees hr he ho ho'
    (fun x hx => X.visible_layers q.1 x (Or.inl hx))
    (fun x hx => X.visible_layers q.1 x (Or.inr hx))).mp h
  have hv : X.Valid q := ⟨hs,hc⟩
  change ω ∈ X.record q
  rw [record, ite_eq_left hv]
  exact hread

theorem covers (hr : 0 < r) :
    (⋃ q : X.Code, X.record q) = finiteShell (radialShell clusterRadius (r : ℝ)) clusterVolume := by
  ext ω
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    have hs := X.shell_of_mem hr hq
    refine ⟨hs,(finite_radius_iff_finite_volume ω).mp ?_⟩
    exact ne_top_of_lt (hs.2.trans_le le_top)
  · intro h
    exact mem_iUnion.mpr ⟨X.read ω, X.mem_record_read hr h.1⟩

/-- The code cylinder lifted to the entire visible product space. -/
def fullExteriorTest (q : X.Code) :
    Set (maskBlock (X.layoutOf q).interior (none : Option (Fin (X.size q.1))) → Bool) :=
  {z | (fun x : (X.layoutOf q).visibleBox (2*r) => z ⟨x.val,x.property.1⟩) = q.2}

theorem measurable_fullExteriorTest (q : X.Code) :
    MeasurableSet (X.fullExteriorTest q) :=
  (measurableSet_singleton q.2).preimage
    (Measurable.of_eval fun _ => measurable_pi_apply _)

abbrev mask (q : X.Code) :=
  maskEquiv (X.layoutOf q).interior (X.layoutOf q).disjoint

theorem record_eq_preimage {q : X.Code} (hv : X.Valid q) :
    X.record q = (infiniteSiteDissection (X.mask q)) ⁻¹' (X.fullExteriorTest q ×ˢ univ) := by
  rw [record, ite_eq_left hv]
  ext ω
  change X.localRead q ω = q.2 ↔ X.localRead q ω = q.2 ∧ _
  simp

/-- All hidden wired counts are independent under a non-null actual
record, before discarding nonattached reservoirs. -/
theorem hidden_independent (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) :
    iIndepFun (fun (i : Fin (X.size q.1)) ω =>
      (X.layoutOf q).wiredMass i ((X.layoutOf q).restrictBits ω i))
      (siteLaw p)[|X.record q] := by
  have hv : X.Valid q := by
    by_contra hn
    simp [record,hn] at hm
  let ν := fun _ : Site => bernoulliMeasure true false p
  let μe := Measure.infinitePi
    (fun _ : maskBlock (X.layoutOf q).interior (none : Option (Fin (X.size q.1))) =>
      bernoulliMeasure true false p)
  let μh := Measure.pi fun i : Fin (X.size q.1) => Measure.infinitePi
    (fun _ : maskBlock (X.layoutOf q).interior (some i) => bernoulliMeasure true false p)
  have hmp : MeasurePreserving (infiniteSiteDissection (X.mask q)) (siteLaw p) (μe.prod μh) := by
    exact measurePreserving_infiniteSiteDissection ν (X.mask q)
  have htest := X.measurable_fullExteriorTest q
  have heq : siteLaw p (X.record q) = μe (X.fullExteriorTest q) := by
    rw [X.record_eq_preimage hv,
      ← Measure.map_apply hmp.measurable (htest.prod MeasurableSet.univ), hmp.map_eq,
      Measure.prod_prod, measure_univ, mul_one]
  rw [X.record_eq_preimage hv]
  exact hidden_counts_independent p (X.layoutOf q).interior (X.layoutOf q).disjoint
    htest (heq ▸ hm)
    (X := (X.layoutOf q).wiredMass)
    (fun i => (X.layoutOf q).measurable_wiredMass (X.finite_interior q.1 i))

abbrev Active (q : X.Code) :=
  {i : Fin (X.size q.1) // (X.layoutOf q).LocalAttached (2*r) (X.complete q) i}

instance (q : X.Code) : Fintype (X.Active q) :=
  Subtype.fintype _

def count (q : X.Code) : ℕ := Fintype.card (X.Active q)

def activeIndex (q : X.Code) (i : Fin (X.count q)) : Fin (X.size q.1) :=
  ((Fintype.equivFin (X.Active q)).symm i).val

theorem activeIndex_injective (q : X.Code) : Injective (X.activeIndex q) :=
  Subtype.val_injective.comp (Fintype.equivFin (X.Active q)).symm.injective

def exteriorMass (q : X.Code) : ℕ :=
  ((X.layoutOf q).localExteriorCluster (2*r) (X.complete q)).ncard

def hiddenMass (q : X.Code) (i : Fin (X.count q)) (ω : Config) : ℕ :=
  (X.layoutOf q).wiredMass (X.activeIndex q i) ((X.layoutOf q).restrictBits ω (X.activeIndex q i))

theorem measurable_hiddenMass (q : X.Code) (i : Fin (X.count q)) :
    Measurable (X.hiddenMass q i) :=
  ((X.layoutOf q).measurable_wiredMass (X.finite_interior q.1 (X.activeIndex q i))).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem mass_add (hr : 0 < r) {q : X.Code} {ω : Config}
    (h : ω ∈ X.record q) :
    (clusterVolume ω).toNat = X.exteriorMass q + ∑ i, X.hiddenMass q i ω := by
  have ho : (X.layoutOf q).BoundariesOpen ω := by
    change (X.layout q.1).BoundariesOpen ω
    rw [← X.select_of_mem h]
    exact X.opened ω
  have hs := X.shell_of_mem hr h
  have hloc := (X.layoutOf q).localExteriorCluster_eq_of_agrees (X.valid_and_agrees_of_mem h).2
  rw [(X.layoutOf q).volume_add_on_shell ho hs, hloc]
  have ha (i : Fin (X.size q.1)) : (X.layoutOf q).LocalAttached (2*r) ω i ↔
      (X.layoutOf q).LocalAttached (2*r) (X.complete q) i := by
    unfold ReservoirGeometry.LocalAttached
    rw [hloc]
  simp only [ha, exteriorMass]
  congr 1
  let f (i : Fin (X.size q.1)) := (X.layoutOf q).wiredMass i ((X.layoutOf q).restrictBits ω i)
  calc
    _ = ∑ i : X.Active q, f i.val := by
      let P (i : Fin (X.size q.1)) := (X.layoutOf q).LocalAttached (2*r) (X.complete q) i
      have hU : (Finset.univ : Finset (X.Active q)) =
          (Finset.univ : Finset (Fin (X.size q.1))).subtype P := by
        ext i
        simp
      change (∑ i, if P i then f i else 0) = ∑ i : X.Active q, f i.val
      rw [hU, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
    _ = ∑ i, X.hiddenMass q i ω :=
      ((Fintype.equivFin (X.Active q)).symm.sum_comp (fun i => f i.val)).symm

/-- The actual triangular shell partition, not a typed record
factorization hypothesis. Only the finite geometric exploration
certificate is supplied. -/
def partition (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1) :
    ReservoirPartition (siteLaw p) (radialShell clusterRadius (r : ℝ)) clusterVolume X.Code where
  record := X.record
  measurable_record := X.measurable_record
  disjoint_record := X.disjoint_record
  covers := X.covers hr
  count := X.count
  exteriorMass := X.exteriorMass
  hiddenMass := X.hiddenMass
  measurable_hidden := X.measurable_hiddenMass
  mass_add := fun _ _ h => X.mass_add hr h
  independent_hidden := fun q hm => by
    change iIndepFun (fun i ω => (X.layoutOf q).wiredMass (X.activeIndex q i)
      ((X.layoutOf q).restrictBits ω (X.activeIndex q i))) (siteLaw p)[|X.record q]
    exact iIndepFun.precomp (g := X.activeIndex q)
      (X.activeIndex_injective q) (X.hidden_independent p hm)

theorem shellCharacteristic_eq_exploration [Fintype M] (hr : 0 < r)
    (p : Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    shellCharacteristic (shellMass p (r : ℝ)) θ =
      ∑ q : X.Code, (siteLaw p).real (X.record q) •
        (latticePhase θ (X.exteriorMass q) *
          ∏ i, ∫ ω, latticePhase θ (X.hiddenMass q i ω) ∂(siteLaw p)[|X.record q]) :=
  (X.partition hr p).shellCharacteristic_eq_records
    (radialShell_measurable measurable_clusterRadius _) measurable_clusterVolume θ

#print axioms covers
#print axioms hidden_independent
#print axioms partition
#print axioms shellCharacteristic_eq_exploration

end ReservoirExploration
end KiwiLean.R404.Triangular
