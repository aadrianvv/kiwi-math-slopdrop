import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases

/-! Compact Schramm--Smirnov hereditary state construction. Bare compactness
does not need local compactness of the space of quadrilaterals, a metric on
that space, or compactness of the individual closed lower sets. For every
ultrafilter the closure of its coordinatewise eventual-true set is a limit.
This proves the topological substance of SS (2011) §3 without importing a
percolation prior as a postulate. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology
namespace KiwiLean.R404.GPSHereditary

structure State {X : Type*} [TopologicalSpace X] (r : X → X → Prop) where
  crossed : Set X
  closed : IsClosed crossed
  lower : ∀ {x y}, r x y → y ∈ crossed → x ∈ crossed

variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

class OpenUpper (r : X → X → Prop) : Prop where
  above_open : ∀ x, IsOpen {y | r x y}
class Approximating (r : X → X → Prop) : Prop extends OpenUpper r where
  below_open : ∀ x, IsOpen {y | r y x}
  below_approaches : ∀ x, x ∈ closure {y | r y x}

def hit (U : Set X) : Set (State r) := {s | ∃ x ∈ U, x ∈ s.crossed}
def miss (x : X) : Set (State r) := {s | x ∉ s.crossed}
def basic (r : X → X → Prop) : Set (Set (State r)) :=
  {B | (∃ x, B = miss x) ∨ ∃ U, IsOpen U ∧ B = hit U}

instance : TopologicalSpace (State r) := generateFrom (basic r)

theorem isOpen_hit {U : Set X} (h : IsOpen U) : IsOpen (hit (r:=r) U) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨U,h,rfl⟩ : hit U ∈ basic r)
theorem isOpen_miss (x : X) : IsOpen (miss (r:=r) x) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨x,rfl⟩ : miss x ∈ basic r)

def eventualSet (F : Ultrafilter (State r)) : Set X := {x | {s | x ∈ s.crossed} ∈ F}

def limit [OpenUpper r] (F : Ultrafilter (State r)) : State r where
  crossed := closure (eventualSet F)
  closed := isClosed_closure
  lower := by
    intro x y hxy hy
    obtain ⟨z,hxz,hz⟩ := mem_closure_iff.mp hy {z | r x z} (OpenUpper.above_open x) hxy
    apply subset_closure
    exact Filter.mem_of_superset hz (fun s hs => s.lower hxz hs)

theorem converges [OpenUpper r] (F : Ultrafilter (State r)) : ↑F ≤ 𝓝 (limit F) := by
  change ↑F ≤ @nhds _ (generateFrom (basic r)) (limit F)
  simp_rw [nhds_generateFrom, le_iInf₂_iff, Filter.le_principal_iff]
  rintro B ⟨hs,(⟨x,rfl⟩|⟨U,hU,rfl⟩)⟩
  · have H : x ∉ eventualSet F := fun h => hs (subset_closure h)
    exact Ultrafilter.compl_mem_iff_notMem.mpr H
  · obtain ⟨x,hxu,hxs⟩ := hs
    obtain ⟨y,hyu,hye⟩ := mem_closure_iff.mp hxs U hU hxu
    exact Filter.mem_of_superset hye (fun s hs => ⟨y,hyu,hs⟩)

instance [OpenUpper r] : CompactSpace (State r) :=
  ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun F _ => ⟨limit F,mem_univ _,converges F⟩⟩

theorem separate_of_different_crossing [Approximating r] {a b : State r} {x : X}
    (ha : x ∈ a.crossed) (hb : x ∉ b.crossed) :
    ∃ U V : Set (State r), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V := by
  obtain ⟨y,hy,hyx⟩ := mem_closure_iff.mp (Approximating.below_approaches (r:=r) x)
    b.crossedᶜ b.closed.isOpen_compl hb
  refine ⟨hit {z | r y z},miss y,isOpen_hit (OpenUpper.above_open y),isOpen_miss y,
    ⟨x,hyx,ha⟩,hy,Set.disjoint_left.mpr ?_⟩
  rintro s ⟨z,hyz,hz⟩ missy
  exact missy (s.lower hyz hz)

@[ext] theorem State.ext_crossed {a b : State r} (h : a.crossed = b.crossed) : a = b := by
  cases a; cases b; cases h; rfl

instance [Approximating r] : T2Space (State r) where
  t2 a b h := by
    classical
    by_cases sub : a.crossed ⊆ b.crossed
    · have hnot : ¬ b.crossed ⊆ a.crossed := fun rev => h (State.ext_crossed (sub.antisymm rev))
      obtain ⟨x,hx,hx'⟩ := not_subset.mp hnot
      obtain ⟨U,V,ho,ho',hu,hv,hd⟩ := separate_of_different_crossing hx hx'
      exact ⟨V,U,ho',ho,hv,hu,hd.symm⟩
    · obtain ⟨x,hx,hx'⟩ := not_subset.mp sub
      exact separate_of_different_crossing hx hx'

#print axioms converges
#print axioms separate_of_different_crossing
end KiwiLean.R404.GPSHereditary
