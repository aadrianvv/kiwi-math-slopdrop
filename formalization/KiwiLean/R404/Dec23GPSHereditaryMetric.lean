import KiwiLean.R404.Dec23GPSHereditaryState
import Mathlib.Topology.Metrizable.Urysohn

/-! A countable dense set of quads determines each closed hereditary state,
and its miss tests together with a countable open-hit basis generate the
state topology. In particular this is a genuinely compact metrizable
space of crossing configurations, not the nonmetrizable uncountable
product of individual crossing bits. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology
namespace KiwiLean.R404.GPSHereditary
variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop} [Approximating r]

theorem dense_miss_predecessor {d : Set X} (hd : Dense d) {s : State r} {x : X} (hx : x ∉ s.crossed) :
    ∃ y ∈ d, r y x ∧ y ∉ s.crossed := by
  obtain ⟨z,hz,hzx⟩ := mem_closure_iff.mp (Approximating.below_approaches (r:=r) x)
    s.crossedᶜ s.closed.isOpen_compl hx
  obtain ⟨y,hy,hy'⟩ := hd.exists_mem_open ((Approximating.below_open (r:=r) x).inter s.closed.isOpen_compl)
    ⟨z,hzx,hz⟩
  exact ⟨y,hy,hy'.1,hy'.2⟩

theorem State.ext_dense {a b : State r} {d : Set X} (hd : Dense d)
    (h : ∀ x ∈ d, x ∈ a.crossed ↔ x ∈ b.crossed) : a = b := by
  apply State.ext_crossed
  ext x
  constructor
  · intro hx; by_contra hb
    obtain ⟨y,hy,hr,hno⟩ := dense_miss_predecessor hd hb
    exact hno ((h y hy).mp (a.lower hr hx))
  · intro hx; by_contra ha
    obtain ⟨y,hy,hr,hno⟩ := dense_miss_predecessor hd ha
    exact hno ((h y hy).mpr (b.lower hr hx))

theorem topology_from_dense {b : Set (Set X)} (hb : IsTopologicalBasis b) {d : Set X} (hd : Dense d) :
    (inferInstance : TopologicalSpace (State r)) = generateFrom (miss '' d ∪ hit '' b) := by
  let c : Set (Set (State r)) := miss '' d ∪ hit '' b
  apply le_antisymm
  · apply le_generateFrom
    rintro u (⟨x,_,rfl⟩|⟨U,hU,rfl⟩)
    · exact isOpen_miss x
    · exact isOpen_hit (hb.isOpen hU)
  · change generateFrom c ≤ generateFrom (basic r)
    apply le_generateFrom
    rintro u (⟨x,rfl⟩|⟨U,hU,rfl⟩)
    · apply @isOpen_iff_forall_mem_open _ (generateFrom c) _ |>.mpr
      intro s hs
      obtain ⟨y,hy,hxy,hy'⟩ := dense_miss_predecessor hd hs
      exact ⟨miss y,fun k hky hkx => hky (k.lower hxy hkx),
        isOpen_generateFrom_of_mem (Or.inl ⟨y,hy,rfl⟩ : miss y ∈ c),hy'⟩
    · apply @isOpen_iff_forall_mem_open _ (generateFrom c) _ |>.mpr
      rintro s ⟨x,hxu,hxs⟩
      obtain ⟨V,hV,hxv,hvu⟩ := hb.exists_subset_of_mem_open hxu hU
      exact ⟨hit V,fun _ ⟨y,hy,hc⟩ => ⟨y,hvu hy,hc⟩,
        isOpen_generateFrom_of_mem (Or.inr ⟨V,hV,rfl⟩ : hit V ∈ c),x,hxv,hxs⟩

instance [SecondCountableTopology X] : SecondCountableTopology (State r) := by
  obtain ⟨d,hcount,hdense⟩ := exists_countable_dense X
  exact ⟨⟨_,(hcount.image _).union ((countable_countableBasis X).image _),
    topology_from_dense (r:=r) (isBasis_countableBasis X) hdense⟩⟩

theorem state_metrizable [SecondCountableTopology X] : MetrizableSpace (State r) := inferInstance

#print axioms State.ext_dense
#print axioms topology_from_dense
#print axioms state_metrizable
end KiwiLean.R404.GPSHereditary
