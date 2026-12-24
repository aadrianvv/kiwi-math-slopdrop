import KiwiLean.R404.TriangularTerminalGeometry
import KiwiLean.R404.TriangularReservoirAtoms
import KiwiLean.R404.ReservoirCountable

/-! R404 §5: actual terminal-shell records. The exterior need not be
a finite configuration: only its selected mode, the set of globally
attached circuits, and the finite exterior cluster mass are recorded.
Resampling hidden face interiors leaves the complete record invariant. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular.ReservoirExploration

variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

abbrev TerminalCode := (m : M) × (Finset (Fin (X.size m)) × ℕ)

instance [Countable M] : Countable X.TerminalCode := by
  unfold TerminalCode
  infer_instance

abbrev terminalLayout (q : X.TerminalCode) := X.layout q.1

def terminalAttached (m : M) (ω : Config) : Finset (Fin (X.size m)) :=
  Finset.univ.filter ((X.layout m).Attached ω)

theorem measurableSet_terminalAttached (m : M) (A : Finset (Fin (X.size m))) :
    MeasurableSet {ω | X.terminalAttached m ω = A} := by
  have he : {ω | X.terminalAttached m ω = A} =
      ⋂ i : Fin (X.size m), if i ∈ A then {ω | (X.layout m).Attached ω i}
        else {ω | (X.layout m).Attached ω i}ᶜ := by
    ext ω
    rw [mem_ofPred_eq, Finset.ext_iff, mem_iInter]
    apply forall_congr'
    intro i
    by_cases h : i ∈ A <;>
      simp [terminalAttached, h]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact (X.layout m).measurableSet_attached i
  · exact ((X.layout m).measurableSet_attached i).compl

def terminalRecord (q : X.TerminalCode) : Set Config :=
  {ω | X.select ω = q.1 ∧ ω ∈ terminalShell clusterRadius (r : ℝ) ∧
    X.terminalAttached q.1 ω = q.2.1 ∧ ((X.terminalLayout q).exteriorCluster ω).ncard = q.2.2}

theorem measurable_terminalRecord (q : X.TerminalCode) :
    MeasurableSet (X.terminalRecord q) :=
  (X.measurableSet_select_fiber q.1).inter
    ((terminalShell_measurable measurable_clusterRadius _).inter
      ((X.measurableSet_terminalAttached q.1 q.2.1).inter
        ((measurableSet_singleton q.2.2).preimage (X.terminalLayout q).measurable_exteriorMass_nat)))

theorem terminalRecord_of_agrees (hr : 0 < r) {q : X.TerminalCode} {ω ω' : Config}
    (hω : ω ∈ X.terminalRecord q)
    (he : Set.EqOn ω ω' (X.terminalLayout q).exterior) :
    ω' ∈ X.terminalRecord q := by
  obtain ⟨hmode,hshell,hattach,hmass⟩ := hω
  have hmode' : X.select ω' = q.1 := by
    have H := X.stable ω ω' (by
      rw [hmode]
      exact fun _ hx => he hx.1)
    exact H.trans hmode
  have ho : (X.terminalLayout q).BoundariesOpen ω := by
    change (X.layout q.1).BoundariesOpen ω
    rw [← hmode]
    exact X.opened ω
  have ho' : (X.terminalLayout q).BoundariesOpen ω' := by
    change (X.layout q.1).BoundariesOpen ω'
    rw [← hmode']
    exact X.opened ω'
  have hshell' := ((X.terminalLayout q).terminalShell_iff_agrees hr ho ho'
      (X.finite_interior q.1) (fun x hx => X.visible_layers q.1 x (Or.inl hx)) he).mp hshell
  have hC := (X.terminalLayout q).exteriorCluster_eq_of_agrees he
  refine ⟨hmode',hshell',?_,hC ▸ hmass⟩
  have hA : X.terminalAttached q.1 ω' = X.terminalAttached q.1 ω := by
    ext i
    simp only [terminalAttached, Finset.mem_filter, Finset.mem_univ, true_and,
      ReservoirGeometry.Attached]
    change (∃ x ∈ (X.terminalLayout q).boundary i, x ∈ (X.terminalLayout q).exteriorCluster ω') ↔ _
    rw [← hC]
  exact hA.trans hattach

def terminalRead (ω : Config) : X.TerminalCode :=
  ⟨X.select ω, X.terminalAttached (X.select ω) ω,
    ((X.layout (X.select ω)).exteriorCluster ω).ncard⟩

theorem terminalRead_eq_of_mem {q : X.TerminalCode} {ω : Config}
    (h : ω ∈ X.terminalRecord q) : X.terminalRead ω = q := by
  rcases q with ⟨m,A,k⟩
  obtain ⟨hm,_,hA,hk⟩ := h
  refine Sigma.ext hm ?_
  rcases hm with rfl
  exact heq_of_eq (Prod.ext hA hk)

theorem disjoint_terminalRecord : Pairwise (Disjoint on X.terminalRecord) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj =>
    h ((X.terminalRead_eq_of_mem hi).symm.trans (X.terminalRead_eq_of_mem hj))

theorem terminalRecord_covers :
    (⋃ q : X.TerminalCode, X.terminalRecord q) =
      finiteShell (terminalShell clusterRadius (r : ℝ)) clusterVolume := by
  ext ω
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    exact ⟨hq.2.1,(finite_radius_iff_finite_volume ω).mp hq.2.1.2⟩
  · rintro ⟨hs,_⟩
    exact mem_iUnion.mpr ⟨X.terminalRead ω,rfl,hs,rfl,rfl⟩

abbrev terminalMask (q : X.TerminalCode) :=
  maskEquiv (X.terminalLayout q).interior (X.terminalLayout q).disjoint

def terminalExteriorComplete (q : X.TerminalCode)
    (z : maskBlock (X.terminalLayout q).interior (none : Option (Fin (X.size q.1))) → Bool) :
    Config := fun x => if h : x ∈ (X.terminalLayout q).exterior then z ⟨x,h⟩ else false

theorem measurable_terminalExteriorComplete (q : X.TerminalCode) :
    Measurable (X.terminalExteriorComplete q) := by
  apply Measurable.of_eval
  intro x
  by_cases h : x ∈ (X.terminalLayout q).exterior
  · simpa only [terminalExteriorComplete, dite_eq_left h] using
      measurable_pi_apply (⟨x,h⟩ : maskBlock (X.terminalLayout q).interior
        (none : Option (Fin (X.size q.1))))
  · simpa only [terminalExteriorComplete, dite_eq_right h] using
      (measurable_const (a := false) : Measurable fun
        _ : (maskBlock (X.terminalLayout q).interior (none : Option (Fin (X.size q.1))) → Bool) => false)

def terminalExteriorTest (q : X.TerminalCode) :=
  (X.terminalExteriorComplete q) ⁻¹' (X.terminalRecord q)

theorem measurable_terminalExteriorTest (q : X.TerminalCode) :
    MeasurableSet (X.terminalExteriorTest q) :=
  (X.measurable_terminalRecord q).preimage (X.measurable_terminalExteriorComplete q)

theorem terminalRecord_eq_preimage (hr : 0 < r) (q : X.TerminalCode) :
    X.terminalRecord q =
      (infiniteSiteDissection (X.terminalMask q)) ⁻¹' (X.terminalExteriorTest q ×ˢ univ) := by
  ext ω
  let ω' := X.terminalExteriorComplete q (infiniteSiteDissection (X.terminalMask q) ω).1
  have he : Set.EqOn ω ω' (X.terminalLayout q).exterior := by
    intro x hx
    dsimp only [ω',terminalExteriorComplete,infiniteSiteDissection]
    rw [dite_eq_left hx]
    rfl
  change ω ∈ X.terminalRecord q ↔ ω' ∈ X.terminalRecord q ∧ _
  simp only [mem_univ,and_true]
  exact ⟨fun h => X.terminalRecord_of_agrees hr h he,
    fun h => X.terminalRecord_of_agrees hr h (fun x hx => (he hx).symm)⟩

def terminalCount (q : X.TerminalCode) : ℕ := Fintype.card ↥q.2.1

def terminalIndex (q : X.TerminalCode) (i : Fin (X.terminalCount q)) : Fin (X.size q.1) :=
  ((Fintype.equivFin ↥q.2.1).symm i).val

theorem terminalIndex_injective (q : X.TerminalCode) :
    Injective (X.terminalIndex q) :=
  Subtype.val_injective.comp (Fintype.equivFin ↥q.2.1).symm.injective

def terminalHiddenMass (q : X.TerminalCode) (i : Fin (X.terminalCount q)) (ω : Config) : ℕ :=
  (X.terminalLayout q).wiredMass (X.terminalIndex q i)
    ((X.terminalLayout q).restrictBits ω (X.terminalIndex q i))

theorem measurable_terminalHiddenMass (q : X.TerminalCode) (i : Fin (X.terminalCount q)) :
    Measurable (X.terminalHiddenMass q i) :=
  ((X.terminalLayout q).measurable_wiredMass
    (X.finite_interior q.1 (X.terminalIndex q i))).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem terminal_mass_add {q : X.TerminalCode} {ω : Config}
    (h : ω ∈ X.terminalRecord q) :
    (clusterVolume ω).toNat = q.2.2 + ∑ i, X.terminalHiddenMass q i ω := by
  have ho : (X.terminalLayout q).BoundariesOpen ω := by
    change (X.layout q.1).BoundariesOpen ω
    rw [← h.1]
    exact X.opened ω
  have hfin : (originCluster ω).Finite :=
    Set.encard_ne_top_iff.mp ((finite_radius_iff_finite_volume ω).mp h.2.1.2)
  rw [(X.terminalLayout q).volume_add_of_finite ho hfin,h.2.2.2]
  congr 1
  let f (i : Fin (X.size q.1)) := (X.terminalLayout q).wiredMass i ((X.terminalLayout q).restrictBits ω i)
  calc
    _ = ∑ i : ↥q.2.1, f i.val := by
      change (∑ i, if (X.terminalLayout q).Attached ω i then f i else 0) = ∑ i : ↥q.2.1, f i.val
      rw [← h.2.2.1,terminalAttached,Finset.sum_coe_sort,Finset.sum_filter]
    _ = ∑ i, X.terminalHiddenMass q i ω :=
      ((Fintype.equivFin ↥q.2.1).symm.sum_comp (fun i => f i.val)).symm

theorem terminalRecord_mass_eq_exterior (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
    (q : X.TerminalCode) :
    siteLaw p (X.terminalRecord q) =
      (Measure.infinitePi fun _ : maskBlock (X.terminalLayout q).interior
        (none : Option (Fin (X.size q.1))) => bernoulliMeasure true false p)
        (X.terminalExteriorTest q) := by
  let μe := Measure.infinitePi fun _ : maskBlock (X.terminalLayout q).interior
      (none : Option (Fin (X.size q.1))) => bernoulliMeasure true false p
  let μh := Measure.pi fun i : Fin (X.size q.1) => Measure.infinitePi fun _ :
      maskBlock (X.terminalLayout q).interior (some i) => bernoulliMeasure true false p
  have hm : MeasurePreserving (infiniteSiteDissection (X.terminalMask q)) (siteLaw p) (μe.prod μh) :=
    measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p) (X.terminalMask q)
  rw [X.terminalRecord_eq_preimage hr q,
    ← Measure.map_apply hm.measurable ((X.measurable_terminalExteriorTest q).prod MeasurableSet.univ),
    hm.map_eq, Measure.prod_prod,measure_univ,mul_one]

theorem terminal_hidden_independent (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
    {q : X.TerminalCode} (hm : siteLaw p (X.terminalRecord q) ≠ 0) :
    iIndepFun (X.terminalHiddenMass q) (siteLaw p)[|X.terminalRecord q] := by
  have hμ := (X.terminalRecord_mass_eq_exterior hr p q) ▸ hm
  rw [X.terminalRecord_eq_preimage hr q]
  exact iIndepFun.precomp (g := X.terminalIndex q) (X.terminalIndex_injective q)
    (hidden_counts_independent p (X.terminalLayout q).interior (X.terminalLayout q).disjoint
      (X.measurable_terminalExteriorTest q) hμ
      (X := (X.terminalLayout q).wiredMass)
      (fun i => (X.terminalLayout q).measurable_wiredMass (X.finite_interior q.1 i)))

theorem terminal_conditional_wiredMassLaw (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
    {q : X.TerminalCode} (hm : siteLaw p (X.terminalRecord q) ≠ 0)
    (i : Fin (X.terminalCount q)) :
    Measure.map (X.terminalHiddenMass q i) (siteLaw p)[|X.terminalRecord q] =
      (X.terminalLayout q).wiredMassLaw (X.terminalIndex q i) p := by
  have hμ := (X.terminalRecord_mass_eq_exterior hr p q) ▸ hm
  let j := X.terminalIndex q i
  let μi := fun k : Fin (X.size q.1) =>
    Measure.infinitePi fun _ : maskBlock (X.terminalLayout q).interior (some k) => bernoulliMeasure true false p
  have hs := infiniteSite_hidden_product_law (fun _ : Site => bernoulliMeasure true false p)
    (X.terminalMask q) (X.measurable_terminalExteriorTest q) hμ
  have h : MeasurePreserving (fun ω : Config => (X.terminalLayout q).restrictBits ω j)
      (siteLaw p)[|(infiniteSiteDissection (X.terminalMask q)) ⁻¹' (X.terminalExteriorTest q ×ˢ univ)]
      ((X.terminalLayout q).interiorLaw j p) := (measurePreserving_eval μi j).comp hs
  rw [X.terminalRecord_eq_preimage hr q]
  change Measure.map ((X.terminalLayout q).wiredMass j ∘ fun ω => (X.terminalLayout q).restrictBits ω j)
    (siteLaw p)[|(infiniteSiteDissection (X.terminalMask q)) ⁻¹' (X.terminalExteriorTest q ×ˢ univ)] =
      (X.terminalLayout q).wiredMassLaw j p
  rw [← Measure.map_map ((X.terminalLayout q).measurable_wiredMass (X.finite_interior q.1 j)) h.measurable,
    h.map_eq, ReservoirGeometry.wiredMassLaw]

/-- The literal countable terminal record partition, with the original
hidden Bernoulli laws and the *untruncated* finite cluster volume. -/
def terminalPartition (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1) :
    ReservoirPartition (siteLaw p) (terminalShell clusterRadius (r : ℝ)) clusterVolume X.TerminalCode where
  record := X.terminalRecord
  measurable_record := X.measurable_terminalRecord
  disjoint_record := X.disjoint_terminalRecord
  covers := X.terminalRecord_covers
  count := X.terminalCount
  exteriorMass := fun q => q.2.2
  hiddenMass := X.terminalHiddenMass
  measurable_hidden := X.measurable_terminalHiddenMass
  mass_add := fun _ _ h => X.terminal_mass_add h
  independent_hidden := fun _ hm => X.terminal_hidden_independent hr p hm

#print axioms terminalRecord_eq_preimage
#print axioms terminal_conditional_wiredMassLaw
#print axioms terminalPartition

end KiwiLean.R404.Triangular.ReservoirExploration
