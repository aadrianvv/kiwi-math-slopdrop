import KiwiLean.R404.SeededReservoirMass
import KiwiLean.R404.TriangularReservoirHighFreq

/-! A bounded-shield analogue of the radial-shell exploration code.
Records see only original exterior bits. The force map for a prescribed
outer circuit is applied after drawing those bits, and does not change
any hidden bit. -/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

structure BoundedReservoirSelection (b : ℕ) (M : Type*) where
  size : M → ℕ
  layout : (m : M) → ReservoirGeometry (Fin (size m))
  seed : Site
  seed_visible : ∀ m, seed ∈ (layout m).exterior
  force : Config → Config
  force_local : ∀ m {ω ω'}, EqOn ω ω' ((layout m).visibleBox b) →
    EqOn (force ω) (force ω') ((layout m).visibleBox b)
  force_hidden : ∀ m (i : Fin (size m)) ω, EqOn (force ω) ω ((layout m).interior i)
  select : Config → Option M
  stable : ∀ {ω ω' m}, select ω = some m → EqOn ω ω' ((layout m).visibleBox b) →
    select ω' = some m
  opened : ∀ {ω m}, select ω = some m → (layout m).BoundariesOpen (force ω)
  bounded : ∀ {ω m}, select ω = some m →
    {x | Walk (openSites (force ω)) seed x} ⊆ {x | siteRadius x ≤ b}
  finite_interior : ∀ m i, ((layout m).interior i).Finite

namespace BoundedReservoirSelection

variable {b : ℕ} {M : Type*} (X : BoundedReservoirSelection b M)

abbrev Code := (m : M) × ((X.layout m).visibleBox b → Bool)

instance [Fintype M] : Fintype X.Code := by
  letI (m : M) : Fintype ((X.layout m).visibleBox b) := ((X.layout m).finite_visibleBox b).fintype
  unfold Code
  infer_instance

abbrev layoutOf (q : X.Code) := X.layout q.1

def read (q : X.Code) (ω : Config) : (X.layoutOf q).visibleBox b → Bool :=
  fun x => ω x.val

def complete (q : X.Code) : Config := fun x =>
  if hx : x ∈ (X.layoutOf q).visibleBox b then q.2 ⟨x,hx⟩ else false

theorem complete_apply (q : X.Code) (x : (X.layoutOf q).visibleBox b) :
    X.complete q x.val = q.2 x := dite_eq_left x.property

def Valid (q : X.Code) : Prop := X.select (X.complete q) = some q.1

def record (q : X.Code) : Set Config :=
  if X.Valid q then {ω | X.read q ω = q.2} else ∅

theorem measurable_record (q : X.Code) : MeasurableSet (X.record q) := by
  by_cases h : X.Valid q
  · rw [record,ite_eq_left h]
    exact (measurableSet_singleton q.2).preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  · simp [record,h]

theorem valid_eqOn_of_mem {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    X.Valid q ∧ EqOn ω (X.complete q) ((X.layoutOf q).visibleBox b) := by
  have hv : X.Valid q := by
    by_contra hn
    simp [record,hn] at h
  have hread : X.read q ω = q.2 := by simpa [record,hv] using h
  refine ⟨hv,fun x hx => ?_⟩
  exact (congrFun hread ⟨x,hx⟩).trans (X.complete_apply q ⟨x,hx⟩).symm

theorem select_of_mem {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    X.select ω = some q.1 := by
  obtain ⟨hv,he⟩ := X.valid_eqOn_of_mem h
  exact X.stable hv he.symm

theorem disjoint_record : Pairwise (Disjoint on X.record) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro ω hu hv
  have he : u.1 = v.1 := Option.some.inj ((X.select_of_mem hu).symm.trans (X.select_of_mem hv))
  apply huv
  cases u with
  | mk m a =>
    cases v with
    | mk m' a' =>
      dsimp only at he
      subst m'
      have h₁ : ∀ x : (X.layout m).visibleBox b, ω x.val = a x := by
        intro x
        exact ((X.valid_eqOn_of_mem hu).2 x.property).trans (X.complete_apply ⟨m,a⟩ x)
      have h₂ : ∀ x : (X.layout m).visibleBox b, ω x.val = a' x := by
        intro x
        exact ((X.valid_eqOn_of_mem hv).2 x.property).trans (X.complete_apply ⟨m,a'⟩ x)
      exact congrArg (fun t => Sigma.mk m t) (funext fun x => (h₁ x).symm.trans (h₂ x))

def successful : Set Config := {ω | ∃ m, X.select ω = some m}

def volume (ω : Config) : ℕ∞ := {x | Walk (openSites (X.force ω)) X.seed x}.encard

theorem volume_ne_top_of_select {ω : Config} {m : M} (h : X.select ω = some m) :
    X.volume ω ≠ ⊤ := by
  apply Set.encard_ne_top_iff.mpr
  refine (finite_latticeBox (b:ℝ)).subset ?_
  intro x hx
  change (siteRadius x:ℝ) ≤ b
  exact_mod_cast X.bounded h hx

theorem covers : (⋃ q : X.Code, X.record q) = finiteShell X.successful X.volume := by
  ext ω
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    have H := X.select_of_mem hq
    exact ⟨⟨q.1,H⟩,X.volume_ne_top_of_select H⟩
  · rintro ⟨⟨m,hm⟩,_⟩
    let q : X.Code := ⟨m,fun x => ω x.val⟩
    have he : EqOn ω (X.complete q) ((X.layout m).visibleBox b) :=
      fun x hx => (X.complete_apply q ⟨x,hx⟩).symm
    have hv : X.Valid q := X.stable hm he
    exact mem_iUnion.mpr ⟨q,by rw [record,ite_eq_left hv]; rfl⟩

def localReach (m : M) (ω : Config) : Set Site :=
  {x | Walk ((X.layout m).localSites b ω) X.seed x}

theorem visibleReach_eq_local {ω : Config} {m : M} (hm : X.select ω = some m) :
    {x | Walk ((X.layout m).exteriorSites (X.force ω)) X.seed x} =
      X.localReach m (X.force ω) := by
  ext x
  constructor
  · intro hx
    refine Walk.restrict_of_component hx ?_
    intro z hz
    exact X.bounded hm (hz.mono Set.inter_subset_left)
  · intro hx
    exact (show Walk _ _ _ from hx).mono Set.inter_subset_left

def exteriorMass (q : X.Code) : ℕ := (X.localReach q.1 (X.force (X.complete q))).ncard

abbrev Active (q : X.Code) :=
  {i : Fin (X.size q.1) // ∃ c ∈ (X.layoutOf q).boundary i,
    c ∈ X.localReach q.1 (X.force (X.complete q))}

instance (q : X.Code) : Fintype (X.Active q) := Subtype.fintype _

def count (q : X.Code) : ℕ := Fintype.card (X.Active q)

def activeIndex (q : X.Code) (i : Fin (X.count q)) : Fin (X.size q.1) :=
  ((Fintype.equivFin (X.Active q)).symm i).val

theorem activeIndex_injective (q : X.Code) : Injective (X.activeIndex q) :=
  Subtype.val_injective.comp (Fintype.equivFin (X.Active q)).symm.injective

def allHiddenMass (q : X.Code) (i : Fin (X.size q.1)) (ω : Config) : ℕ :=
  (X.layoutOf q).wiredMass i ((X.layoutOf q).restrictBits ω i)

def hiddenMass (q : X.Code) (i : Fin (X.count q)) (ω : Config) : ℕ :=
  X.allHiddenMass q (X.activeIndex q i) ω

theorem measurable_hiddenMass (q : X.Code) (i : Fin (X.count q)) :
    Measurable (X.hiddenMass q i) :=
  ((X.layoutOf q).measurable_wiredMass (X.finite_interior q.1 (X.activeIndex q i))).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem localReach_of_record {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    {x | Walk ((X.layoutOf q).exteriorSites (X.force ω)) X.seed x} =
      X.localReach q.1 (X.force (X.complete q)) := by
  rw [X.visibleReach_eq_local (X.select_of_mem h)]
  have he := X.force_local q.1 ((X.valid_eqOn_of_mem h).2)
  unfold localReach
  rw [ReservoirGeometry.EqOn.localSites_eq _ he]

theorem active_iff_attached {q : X.Code} {ω : Config} (h : ω ∈ X.record q)
    (i : Fin (X.size q.1)) :
    (∃ c ∈ (X.layoutOf q).boundary i, Walk ((X.layoutOf q).exteriorSites (X.force ω)) X.seed c) ↔
      ∃ c ∈ (X.layoutOf q).boundary i, c ∈ X.localReach q.1 (X.force (X.complete q)) := by
  change (∃ c ∈ (X.layoutOf q).boundary i,
    c ∈ {x | Walk ((X.layoutOf q).exteriorSites (X.force ω)) X.seed x}) ↔ _
  rw [X.localReach_of_record h]

theorem count_eq_size_of_allAttached {q : X.Code} {ω : Config} (h : ω ∈ X.record q)
    (ha : ∀ i, ∃ c ∈ (X.layoutOf q).boundary i,
      Walk ((X.layoutOf q).exteriorSites (X.force ω)) X.seed c) : X.count q = X.size q.1 := by
  have E : X.Active q ≃ Fin (X.size q.1) :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,
      fun i => ⟨⟨i,(X.active_iff_attached h i).mp (ha i)⟩,rfl⟩⟩
  exact (Fintype.card_congr E).trans (Fintype.card_fin _)

theorem mass_add {q : X.Code} {ω : Config} (h : ω ∈ X.record q) :
    (X.volume ω).toNat = X.exteriorMass q + ∑ i, X.hiddenMass q i ω := by
  have hs := X.select_of_mem h
  have hfinite : {x | Walk (openSites (X.force ω)) X.seed x}.Finite :=
    Set.encard_ne_top_iff.mp (X.volume_ne_top_of_select hs)
  have hid (i : Fin (X.size q.1)) : (X.layoutOf q).restrictBits (X.force ω) i =
      (X.layoutOf q).restrictBits ω i := funext fun x => X.force_hidden q.1 i ω x.property
  have H := (X.layoutOf q).seededMass_eq_visible_add_hidden_of_finite
    (X.opened hs) (X.seed_visible q.1) hfinite
  change {x | Walk (openSites (X.force ω)) X.seed x}.ncard = _
  rw [X.localReach_of_record h] at H
  simp_rw [X.active_iff_attached h,hid] at H
  rw [H]
  congr 1
  let P (i : Fin (X.size q.1)) := ∃ c ∈ (X.layoutOf q).boundary i,
    c ∈ X.localReach q.1 (X.force (X.complete q))
  let f (i : Fin (X.size q.1)) := X.allHiddenMass q i ω
  calc
    (∑ i, if P i then f i else 0) = ∑ i : X.Active q, f i.val := by
      have hU : (Finset.univ : Finset (X.Active q)) = (Finset.univ : Finset (Fin (X.size q.1))).subtype P := by
        ext i
        simp
      change _ = ∑ i ∈ (Finset.univ : Finset (X.Active q)), f i.val
      rw [hU, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
    _ = ∑ i, X.hiddenMass q i ω :=
      ((Fintype.equivFin (X.Active q)).symm.sum_comp (fun i => f i.val)).symm

def fullExteriorTest (q : X.Code) :
    Set (maskBlock (X.layoutOf q).interior (none : Option (Fin (X.size q.1))) → Bool) :=
  {z | (fun x : (X.layoutOf q).visibleBox b => z ⟨x.val,x.property.1⟩) = q.2}

theorem measurable_fullExteriorTest (q : X.Code) :
    MeasurableSet (X.fullExteriorTest q) :=
  (measurableSet_singleton q.2).preimage (Measurable.of_eval fun _ => measurable_pi_apply _)

abbrev mask (q : X.Code) := maskEquiv (X.layoutOf q).interior (X.layoutOf q).disjoint

theorem record_eq_preimage {q : X.Code} (hv : X.Valid q) :
    X.record q = (infiniteSiteDissection (X.mask q)) ⁻¹' (X.fullExteriorTest q ×ˢ univ) := by
  rw [record,ite_eq_left hv]
  ext ω
  change X.read q ω = q.2 ↔ X.read q ω = q.2 ∧ _
  simp

private theorem fullExteriorTest_positive (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) :
    (Measure.infinitePi
      (fun _ : maskBlock (X.layoutOf q).interior (none : Option (Fin (X.size q.1))) =>
        bernoulliMeasure true false p)) (X.fullExteriorTest q) ≠ 0 := by
  have hv : X.Valid q := by
    by_contra hn
    simp [record,hn] at hm
  let ν := fun _ : Site => bernoulliMeasure true false p
  let μe := Measure.infinitePi
    (fun _ : maskBlock (X.layoutOf q).interior (none : Option (Fin (X.size q.1))) =>
      bernoulliMeasure true false p)
  let μi := fun j : Fin (X.size q.1) => Measure.infinitePi
    (fun _ : maskBlock (X.layoutOf q).interior (some j) => bernoulliMeasure true false p)
  have hp : MeasurePreserving (infiniteSiteDissection (X.mask q)) (siteLaw p) (μe.prod (Measure.pi μi)) :=
    measurePreserving_infiniteSiteDissection ν (X.mask q)
  have heq : siteLaw p (X.record q) = μe (X.fullExteriorTest q) := by
    rw [X.record_eq_preimage hv,
      ← Measure.map_apply hp.measurable ((X.measurable_fullExteriorTest q).prod MeasurableSet.univ),
      hp.map_eq,Measure.prod_prod,measure_univ,mul_one]
  exact heq ▸ hm

/-- All untouched hidden bits retain their law under the original
exterior-only site-law conditioning. No independence of the forced
configuration is asserted or used. -/
theorem conditional_hidden_product (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) :
    MeasurePreserving (fun ω : Config => (infiniteSiteDissection (X.mask q) ω).2)
      (siteLaw p)[|X.record q]
      (Measure.pi fun j : Fin (X.size q.1) => Measure.infinitePi
        (fun _ : (X.layoutOf q).interior j => bernoulliMeasure true false p)) := by
  have hv : X.Valid q := by
    by_contra hn
    simp [record,hn] at hm
  rw [X.record_eq_preimage hv]
  exact infiniteSite_hidden_product_law (fun _ : Site => bernoulliMeasure true false p) (X.mask q)
    (X.measurable_fullExteriorTest q) (X.fullExteriorTest_positive p hm)

theorem conditional_wiredMassLaw (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) (i : Fin (X.count q)) :
    Measure.map (X.hiddenMass q i) (siteLaw p)[|X.record q] =
      (X.layoutOf q).wiredMassLaw (X.activeIndex q i) p := by
  let j := X.activeIndex q i
  let μi := fun j : Fin (X.size q.1) => Measure.infinitePi
    (fun _ : (X.layoutOf q).interior j => bernoulliMeasure true false p)
  have h : MeasurePreserving (fun ω => (X.layoutOf q).restrictBits ω j)
      (siteLaw p)[|X.record q] (μi j) :=
    (measurePreserving_eval μi j).comp (X.conditional_hidden_product p hm)
  change Measure.map ((X.layoutOf q).wiredMass j ∘ fun ω => (X.layoutOf q).restrictBits ω j)
    (siteLaw p)[|X.record q] = (X.layoutOf q).wiredMassLaw j p
  rw [← Measure.map_map ((X.layoutOf q).measurable_wiredMass (X.finite_interior q.1 j)) h.measurable,
    h.map_eq,ReservoirGeometry.wiredMassLaw]
  rfl

theorem independent_hidden (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) :
    iIndepFun (X.hiddenMass q) (siteLaw p)[|X.record q] := by
  have hv : X.Valid q := by
    by_contra hn
    simp [record,hn] at hm
  have ht := hidden_counts_independent p (X.layoutOf q).interior (X.layoutOf q).disjoint
    (X.measurable_fullExteriorTest q) (X.fullExteriorTest_positive p hm)
    (X := (X.layoutOf q).wiredMass)
    (fun i => (X.layoutOf q).measurable_wiredMass (X.finite_interior q.1 i))
  rw [X.record_eq_preimage hv]
  exact iIndepFun.precomp (g := X.activeIndex q) (X.activeIndex_injective q) ht

/-- Literal bounded-volume partition, with the original independent
site law before conditioning. -/
def partition (p : Set.Icc (0 : ℝ) 1) :
    ReservoirPartition (siteLaw p) X.successful X.volume X.Code where
  record := X.record
  measurable_record := X.measurable_record
  disjoint_record := X.disjoint_record
  covers := X.covers
  count := X.count
  exteriorMass := X.exteriorMass
  hiddenMass := X.hiddenMass
  measurable_hidden := X.measurable_hiddenMass
  mass_add := fun _ _ h => X.mass_add h
  independent_hidden := fun _ hm => X.independent_hidden p hm

end BoundedReservoirSelection

#print axioms BoundedReservoirSelection.partition
#print axioms BoundedReservoirSelection.conditional_wiredMassLaw

end KiwiLean.R404.Triangular

