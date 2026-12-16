import KiwiLean.R404.ReservoirTerminal
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.ENat

/-! R404: the concrete critical/near-critical triangular site model.
The configurations are independent Boolean site colors on ℤ², in the
basis (1, e^{iπ/3}). Volume may be infinite; the empty cluster has
volume and radius zero. This file supplies measurable statistics,
not RSW, attachment estimates, or a spatial scaling limit. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Real ProbabilityTheory Classical

namespace KiwiLean.R404.Triangular

abbrev Site := ℤ × ℤ
abbrev Config := Site → Bool

/-- Steps ±(1,0), ±(0,1), ±(1,-1) in the lattice basis. -/
def adjacent (x y : Site) : Prop :=
  (|y.1 - x.1| = 1 ∧ y.2 = x.2) ∨
    (y.1 = x.1 ∧ |y.2 - x.2| = 1) ∨
    (y.1 + y.2 = x.1 + x.2 ∧ |y.1 - x.1| = 1)

/-- A finite candidate path from the origin to x, before colors are read. -/
def PathTo (n : ℕ) (x : Site) :=
  {u : Fin (n+1) → Site // u 0 = 0 ∧ u (Fin.last n) = x ∧
    ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ)}

instance (n : ℕ) (x : Site) : Countable (PathTo n x) :=
  Subtype.val_injective.countable

/-- The open origin cluster, defined by finite open paths. In particular
the zero-length path is only usable when zero itself is open. -/
def originCluster (ω : Config) : Set Site :=
  {x | ∃ n : ℕ, ∃ u : PathTo n x, ∀ i, ω (u.val i) = true}

theorem measurableSet_mem_originCluster (x : Site) :
    MeasurableSet {ω | x ∈ originCluster ω} := by
  have he : {ω | x ∈ originCluster ω} =
      ⋃ n : ℕ, ⋃ u : PathTo n x, ⋂ i, {ω | ω (u.val i) = true} := by
    ext ω
    simp [originCluster]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u =>
    MeasurableSet.iInter fun i => (measurableSet_singleton true).preimage (measurable_pi_apply _)

theorem origin_mem_iff (ω : Config) : (0 : Site) ∈ originCluster ω ↔ ω 0 = true := by
  constructor
  · rintro ⟨n, u, hu⟩
    simpa only [u.property.1] using hu 0
  · intro h
    exact ⟨0, ⟨fun _ => 0, rfl, rfl, fun i => Fin.elim0 i⟩, fun _ => h⟩

theorem originCluster_empty_of_closed {ω : Config} (h : ω 0 = false) :
    originCluster ω = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨n, u, hu⟩
  have hh := hu 0
  rw [u.property.1, h] at hh
  contradiction

/-- Max norm in lattice coordinates. -/
def siteRadius (x : Site) : ℕ := max x.1.natAbs x.2.natAbs

def latticeBox (r : ℝ) : Set Site := {x | (siteRadius x : ℝ) ≤ r}

/-- Sites never reached by an open path contribute zero to the supremum. -/
def clusterRadius (ω : Config) : ℝ≥0∞ :=
  ⨆ x : Site, if x ∈ originCluster ω then (siteRadius x : ℝ≥0∞) else 0

def clusterVolume (ω : Config) : ℕ∞ := (originCluster ω).encard

theorem measurable_clusterRadius : Measurable clusterRadius := by
  exact Measurable.iSup fun x => measurable_const.ite (measurableSet_mem_originCluster x) measurable_const

/-- Counting a measurable family of lattice subsets gives a measurable
extended natural, including the fiber at infinity. -/
theorem measurable_encard_family {C : Config → Set Site}
    (hC : ∀ x, MeasurableSet {ω | x ∈ C ω}) : Measurable (fun ω => (C ω).encard) := by
  have hge (n : ℕ) : MeasurableSet {ω | (n : ℕ∞) ≤ (C ω).encard} := by
    have eq : {ω | (n : ℕ∞) ≤ (C ω).encard} =
        ⋃ u : {u : Fin n → Site // Function.Injective u}, ⋂ i, {ω | u.val i ∈ C ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Set.le_encard_iff_exists_fin_injective]
      exact ⟨fun ⟨u, h, hi⟩ => ⟨⟨u, hi⟩, h⟩, fun ⟨u, h⟩ => ⟨u.val, h, u.property⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iInter fun i => hC (u.val i)
  have heq (k : ℕ∞) : MeasurableSet {ω | (C ω).encard = k} := by
    induction k using ENat.recTopCoe with
    | top =>
      have he : {ω | (C ω).encard = ⊤} =
          ⋂ n : ℕ, {ω | (n : ℕ∞) ≤ (C ω).encard} := by ext ω; simp [ENat.eq_top_iff_forall_ge]
      rw [he]
      exact MeasurableSet.iInter hge
    | coe n =>
      have he : {ω | (C ω).encard = (n : ℕ∞)} =
          {ω | (n : ℕ∞) ≤ (C ω).encard} ∩ ({ω | ((n+1 : ℕ) : ℕ∞) ≤ (C ω).encard})ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
        generalize h : (C ω).encard = N
        induction N using ENat.recTopCoe with
        | top => simp
        | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
      rw [he]
      exact (hge n).inter (hge (n+1)).compl
  intro s hs
  have he : (fun ω => (C ω).encard) ⁻¹' s =
      ⋃ k : s, {ω | (C ω).encard = (k : ℕ∞)} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k => heq k.1

theorem measurable_clusterVolume : Measurable clusterVolume :=
  measurable_encard_family measurableSet_mem_originCluster

theorem siteRadius_le_clusterRadius {ω : Config} {x : Site} (hx : x ∈ originCluster ω) :
    (siteRadius x : ℝ≥0∞) ≤ clusterRadius ω := by
  unfold clusterRadius
  refine le_iSup_of_le x ?_
  simp [hx]

/-- The model's actual probability law, not an arbitrary measure on
cluster size. It includes both critical and near-critical parameters. -/
def siteLaw (p : Set.Icc (0 : ℝ) 1) : Measure Config :=
  Measure.infinitePi (fun _ : Site => bernoulliMeasure true false p)

instance (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (siteLaw p) := by
  unfold siteLaw
  infer_instance

#print axioms measurable_clusterRadius
#print axioms measurable_clusterVolume
#print axioms siteLaw

end KiwiLean.R404.Triangular
