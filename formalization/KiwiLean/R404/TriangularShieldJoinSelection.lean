import KiwiLean.R404.TriangularShieldWindowMask
import KiwiLean.R404.TriangularLocalizedExteriorWalk
import KiwiLean.R404.TriangularOrdinaryShieldOpen

/-! R404 §8, replace the open witness circuits by their selected
outermost versions and reroute each join in its own visible rectangle. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem literalShieldRootTest_sites (l : ℕ) :
    (↑(literalShieldRootTest l).sites : Set Site) = shieldRootWindow l :=
  Set.Finite.coe_toFinset _

theorem literalShieldOpenTest_join_sites {l : ℕ} {i : ShieldOpenIndex} (hi : i.1 ≠ 0) :
    (↑(literalShieldOpenTest l i).sites : Set Site) = shieldOpenWindow l i := by
  rw [literalShieldOpenTest,ite_eq_right hi]
  exact Set.Finite.coe_toFinset _

theorem literalShieldRootTest_iff {l : ℕ} {ω : Config} :
    ω ∈ (literalShieldRootTest l).event ↔
      ∃ C : AnnularCandidate (shieldCenter l 1) l, C.IsOpen ω ∧
        ∃ x ∈ C.boundary, Walk (openSites ω ∩ shieldRootWindow l) 0 x := by
  have H := literalShieldRootTest_sites l
  constructor
  · rintro ⟨C,hC,x,hx,hw⟩
    refine ⟨C,fun z hz => (hC hz).1,x,hx,?_⟩
    rw [← H]
    exact hw
  · rintro ⟨C,hC,x,hx,hw⟩
    refine ⟨C,?_,x,hx,?_⟩
    · intro z hz
      have hR : z ∈ (↑(literalShieldRootTest l).sites : Set Site) :=
        H.symm ▸ shieldRootWindow_contains_first_box l (C.boundary_subset_box hz)
      exact ⟨hC hz,hR⟩
    · rw [← H] at hw
      exact hw

theorem literalShieldOpenTest_join_iff {l : ℕ} {i : ShieldOpenIndex} (hi : i.1 ≠ 0) {ω : Config} :
    ω ∈ (literalShieldOpenTest l i).event ↔
      ∃ (C : AnnularCandidate (shieldCenter l i.2) l) (D : AnnularCandidate (shieldCenter l (i.2+1)) l),
        C.IsOpen ω ∧ D.IsOpen ω ∧ ∃ x ∈ C.boundary, ∃ y ∈ D.boundary,
          Walk (openSites ω ∩ shieldOpenWindow l i) x y := by
  have H := literalShieldOpenTest_join_sites (l := l) hi
  rw [literalShieldOpenTest,ite_eq_right hi] at H ⊢
  constructor
  · rintro ⟨C,D,hC,hD,x,hx,y,hy,hw⟩
    refine ⟨C,D,fun z hz => (hC hz).1,fun z hz => (hD hz).1,x,hx,y,hy,?_⟩
    rw [← H]
    exact hw
  · rintro ⟨C,D,hC,hD,x,hx,y,hy,hw⟩
    refine ⟨C,D,?_,?_,x,hx,y,hy,?_⟩
    · intro z hz
      have hR := (congrArg (fun R : Set Site => z ∈ R) H).mpr
        (shieldOpenWindow_contains_circuit_box l i (C.boundary_subset_box hz))
      exact ⟨hC hz,hR⟩
    · intro z hz
      have hR := (congrArg (fun R : Set Site => z ∈ R) H).mpr
        (shieldOpenWindow_contains_next_box l i hi (D.boundary_subset_box hz))
      exact ⟨hD hz,hR⟩
    · rw [← H] at hw
      exact hw

namespace ShieldMode

variable {k l : ℕ} (m : ShieldMode k l) {ω : Config} (hm : m.Selected ω) (hl : 0 < l)

include hm in
theorem root_exterior_walk (hk : 0 < k)
    (henv : AnnularCandidate.ExteriorEnvelope (shieldCenter l 1) l)
    (h : ω ∈ (literalShieldRootTest l).event) :
    ∃ c ∈ (m ⟨0,hk⟩).boundary,
      Walk ((m.layout hl).exteriorSites ω ∩ shieldRootWindow l) 0 c := by
  let j : Fin k := ⟨0,hk⟩
  let U := openSites ω ∩ shieldRootWindow l
  obtain ⟨D,hD,x,hx,hw⟩ := literalShieldRootTest_iff.mp h
  have hv : D.boundary ⊆ U := fun _ hz =>
    ⟨hD hz,shieldRootWindow_contains_first_box l (D.boundary_subset_box hz)⟩
  obtain ⟨a,ha,hA⟩ := AnnularCandidate.walk_reaches_replacement
    (AnnularCandidate.selected_inside_contains_open henv (hm j) hD)
    hv hx (origin_notMem_shieldReservoirBox hl j) hw.symm
  exact ⟨a,ha,(m.layout hl).walk_exterior_in_window (m.boundariesOpen_of_selected hm hl)
    (m.rootWindow_contains_boundary_of_touches hl) ((m.layout hl).origin_visible)
    ((m.layout hl).boundary_subset_exterior j ha) hA⟩

def shieldJoinLabel (j : Fin k) : ShieldOpenIndex := (1,(j.val:ℤ)+1)

def shieldNext (j : Fin k) (hj : j.val+1 < k) : Fin k := ⟨j.val+1,hj⟩

include hm in
theorem join_exterior_walk
    (hEnv : ∀ j : Fin k, AnnularCandidate.ExteriorEnvelope (shieldCenter l ((j.val:ℤ)+1)) l)
    (j : Fin k) (hj : j.val+1 < k)
    (h : ω ∈ (literalShieldOpenTest l (shieldJoinLabel j)).event) :
    ∃ a ∈ (m j).boundary, ∃ b ∈ (m (shieldNext j hj)).boundary,
      Walk ((m.layout hl).exteriorSites ω ∩ shieldOpenWindow l (shieldJoinLabel j)) a b := by
  let i := shieldJoinLabel j
  let j' := shieldNext j hj
  let U := openSites ω ∩ shieldOpenWindow l i
  have hi : i.1 ≠ 0 := by change (1:Fin 2) ≠ 0; decide
  obtain ⟨C,D,hC,hD,x,hx,y,hy,hw⟩ := (literalShieldOpenTest_join_iff hi).mp h
  have hcU : C.boundary ⊆ U := fun _ hz =>
    ⟨hC hz,shieldOpenWindow_contains_circuit_box l i (C.boundary_subset_box hz)⟩
  have hdU : D.boundary ⊆ U := fun _ hz =>
    ⟨hD hz,shieldOpenWindow_contains_next_box l i hi (D.boundary_subset_box hz)⟩
  have hdis := Set.disjoint_left.mp (disjoint_shield_centers_boxes hl i.2)
  have hyout : y ∉ boxAround (shieldCenter l i.2) l := fun hY => hdis hY (D.boundary_subset_box hy)
  obtain ⟨a,ha,hA⟩ := AnnularCandidate.walk_reaches_replacement
    (AnnularCandidate.selected_inside_contains_open (hEnv j) (hm j) hC)
    hcU hx hyout hw
  have haout : a ∉ boxAround (shieldCenter l (i.2+1)) l :=
    hdis ((m j).boundary_subset_box ha)
  obtain ⟨b,hb,hB⟩ := AnnularCandidate.walk_reaches_replacement
    (AnnularCandidate.selected_inside_contains_open (hEnv j') (hm j') hD)
    hdU hy haout hA
  exact ⟨a,ha,b,hb,(m.layout hl).walk_exterior_in_window (m.boundariesOpen_of_selected hm hl)
    (m.joinWindow_contains_boundary_of_touches hl hi) ((m.layout hl).boundary_subset_exterior j ha)
    ((m.layout hl).boundary_subset_exterior j' hb) hB⟩

end ShieldMode

#print axioms ShieldMode.root_exterior_walk
#print axioms ShieldMode.join_exterior_walk

end KiwiLean.R404.Triangular

