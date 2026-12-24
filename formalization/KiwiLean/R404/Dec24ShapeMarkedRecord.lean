import KiwiLean.R404.Dec24ShapeMarkedGeometry

/-! R404 / K1613, §2. An original exterior event is split by the actual
joint mark event and the newly visible integer mass. Each subevent is
measurable using only sites outside the surviving interiors. Those
interiors supply the rest of the finite cluster volume additively. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

def markedRecord (E : Set Config) (A : Finset ι) {m : ℕ} (x : Fin m → Site) (b : ℕ) :
    Set Config := E ∩ jointOrigin x ∩
      {ω | ((G.sublayout (G.retain A x)).exteriorCluster ω).ncard = b}

theorem measurable_markedRecord {E : Set Config} (hE : MeasurableSet E)
    (A : Finset ι) {m : ℕ} (x : Fin m → Site) (b : ℕ) :
    MeasurableSet (G.markedRecord E A x b) :=
  (hE.inter (measurableSet_jointOrigin x)).inter
    ((measurableSet_singleton b).preimage (G.sublayout (G.retain A x)).measurable_exteriorMass_nat)

theorem markedRecord_covers (E : Set Config) (A : Finset ι) {m : ℕ} (x : Fin m → Site) :
    (⋃ b : ℕ, G.markedRecord E A x b) = E ∩ jointOrigin x := by
  ext ω
  simp [markedRecord]

theorem markedRecord_disjoint (E : Set Config) (A : Finset ι) {m : ℕ} (x : Fin m → Site) :
    Pairwise (Disjoint on G.markedRecord E A x) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ => h (h₁.2.symm.trans h₂.2)

/-- Exterior-stability is the existing unmarked event's ordinary property;
the preservation of joint membership after the extra reveal is proved. -/
theorem markedRecord_stable {E : Set Config} (A : Finset ι) {m : ℕ} (x : Fin m → Site)
    (b : ℕ) (hop : ∀ ω ∈ E, G.BoundariesOpen ω)
    (hes : ∀ ω ∈ E, ∀ ω', Set.EqOn ω ω' G.exterior → ω' ∈ E)
    {ω ω' : Config} (hw : ω ∈ G.markedRecord E A x b)
    (he : Set.EqOn ω ω' (G.sublayout (G.retain A x)).exterior) :
    ω' ∈ G.markedRecord E A x b := by
  have he' : ω' ∈ E := hes ω hw.1.1 ω'
    (fun _ hz => he (G.exterior_subset_sublayout _ hz))
  have hm := (G.joint_marked_read A x (hop ω hw.1.1) (hop ω' he') he).mp hw.1.2
  have eqC := (G.sublayout (G.retain A x)).exteriorCluster_eq_of_agrees he
  exact ⟨⟨he',hm⟩,(congrArg (fun s : Set Site => s.ncard) eqC).symm.trans hw.2⟩

/-- All indices which we retain really attach; conditioning on the marks
does not impose a new volume/phase identity. -/
theorem mass_on_markedRecord {E : Set Config} (A : Finset ι) {m : ℕ} (x : Fin m → Site)
    (b : ℕ) (hop : ∀ ω ∈ E, G.BoundariesOpen ω)
    (hfin : ∀ ω ∈ E, (originCluster ω).Finite)
    (ha : ∀ ω ∈ E, ∀ i ∈ A, G.Attached ω i)
    {ω : Config} (hw : ω ∈ G.markedRecord E A x b) :
    (clusterVolume ω).toNat = b + ∑ i : ↥(G.retain A x), G.wiredMass i.val (G.restrictBits ω i.val) := by
  let H := G.sublayout (G.retain A x)
  have hc : (H.exteriorCluster ω).ncard = b := hw.2
  have hA (i : ↥(G.retain A x)) : H.Attached ω i :=
    G.sublayout_attached (ha ω hw.1.1 i.val (Finset.mem_filter.mp i.property).1) _ i.property
  have h := H.volume_add_of_finite (G.open_sublayout (hop ω hw.1.1) _) (hfin ω hw.1.1)
  have lift (i : ↥(G.retain A x)) : H.wiredMass i (H.restrictBits ω i) =
      G.wiredMass i.val (G.restrictBits ω i.val) := rfl
  simpa only [hc,hA,ite_true,lift] using h

#print axioms markedRecord_stable
#print axioms mass_on_markedRecord
end KiwiLean.R404.Triangular.ReservoirGeometry
