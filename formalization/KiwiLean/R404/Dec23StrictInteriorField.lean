import KiwiLean.R404.TriangularAnnularCandidate

/-! Fixed outer circuit: wire its vertices, retain the input exactly in
its strict interior, and close every other site. The strip's original
fresh event really yields a walled component reaching the wired circuit. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l)
def forceCircuit (ω : Config) : Config := fun x =>
  if x ∈ C.boundary then true else if x ∈ C.inside then ω x else false

theorem forceCircuit_agrees_inside (ω : Config) :
    Set.EqOn (C.forceCircuit ω) ω C.inside := by
  intro x hx
  have hn : x ∉ C.boundary := fun hw =>
    Set.disjoint_left.mp (C.val.inside_disjoint_vertices 0) hx hw
  simp [forceCircuit,hn,hx]

theorem forceCircuit_open_support (ω : Config) :
    openSites (C.forceCircuit ω) = C.boundary ∪ (openSites ω ∩ C.inside) := by
  ext x
  by_cases hb : x ∈ C.boundary
  · simp [openSites,forceCircuit,hb]
  · by_cases hi : x ∈ C.inside <;> simp [openSites,forceCircuit,hb,hi]

theorem finite_forceCircuit_openSites (ω : Config) :
    (openSites (C.forceCircuit ω)).Finite := by
  rw [C.forceCircuit_open_support ω]
  exact ((finite_boxAround 0 l).subset C.boundary_subset_box).union
    (C.finite_inside.subset inter_subset_right)

theorem boundary_subset_forceCircuit (ω : Config) :
    C.boundary ⊆ openSites (C.forceCircuit ω) := by
  rw [C.forceCircuit_open_support ω]
  exact subset_union_left

def fixedInteriorCount (seed : Site) (ω : Config) : ℕ :=
  (C.inside ∩ {x | Walk (openSites (C.forceCircuit ω)) seed x}).ncard


#print axioms forceCircuit_open_support
#print axioms fixedInteriorCount
end AnnularCandidate
end KiwiLean.R404.Triangular
