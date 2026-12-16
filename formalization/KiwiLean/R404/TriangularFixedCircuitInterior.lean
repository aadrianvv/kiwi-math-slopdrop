import KiwiLean.R404.TriangularFixedCircuitWidth

/-! The exact §7 reservoir variable excludes the forced circuit itself.
Its characteristic norm is invariant under that deterministic shift. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l)

def fixedInteriorCount (seed : Site) (ω : Config) : ℕ :=
  (C.inside ∩ {x | Walk (openSites (C.forceCircuit ω)) seed x}).ncard

theorem fixedComponent_eq_boundary_union {seed : Site} (hs : seed ∈ C.boundary) (ω : Config) :
    {x | Walk (openSites (C.forceCircuit ω)) seed x} =
      C.boundary ∪ (C.inside ∩ {x | Walk (openSites (C.forceCircuit ω)) seed x}) := by
  ext x
  constructor
  · intro hx
    have H := (show Walk (openSites (C.forceCircuit ω)) seed x from hx).target_mem
    rw [C.forceCircuit_open_support ω] at H
    exact H.elim Or.inl (fun h => Or.inr ⟨h.2,hx⟩)
  · rintro (hb | hi)
    · exact (C.val.walk_vertices hs hb).mono (C.boundary_subset_forceCircuit ω)
    · exact hi.2

theorem fixedComponent_ncard_eq {seed : Site} (hs : seed ∈ C.boundary) (ω : Config) :
    {x | Walk (openSites (C.forceCircuit ω)) seed x}.ncard =
      C.boundary.ncard + C.fixedInteriorCount seed ω := by
  conv_lhs => rw [C.fixedComponent_eq_boundary_union hs ω]
  apply Set.ncard_union_eq
  · exact (C.val.inside_disjoint_vertices 0).symm.mono_right inter_subset_left
  · exact (finite_boxAround 0 l).subset C.boundary_subset_box
  · exact C.finite_inside.subset inter_subset_left

theorem fixedInterior_characteristic_norm_eq
    (ht : 0 < t) (h : 1200*t ≤ l)
    (henv : ∀ j : Fin (reservoirStripCount l t), ExteriorEnvelope (C.forcedStripCenter ht h j) t)
    {seed : Site} (hs : seed ∈ C.boundary) (p : Set.Icc (0:ℝ) 1) (θ : ℝ) :
    let X := C.fixedCircuitSelection ht h henv hs
    ‖∫ ω, latticePhase θ (C.fixedInteriorCount seed ω) ∂siteLaw p‖ =
      ‖shellCharacteristic (measuredShellMass (siteLaw p) Set.univ X.volume) θ‖ := by
  let X := C.fixedCircuitSelection ht h henv hs
  have hf (ω : Config) : X.volume ω ≠ ⊤ :=
    X.volume_ne_top_of_select (m := C.forceStripModeOf ht h ω) rfl
  have hu : finiteShell Set.univ X.volume = Set.univ :=
    Set.eq_univ_of_forall (fun ω => ⟨mem_univ _,hf ω⟩)
  have he (ω : Config) : (X.volume ω).toNat = C.boundary.ncard + C.fixedInteriorCount seed ω := by
    change {x | Walk (openSites (C.forceCircuit ω)) seed x}.ncard = _
    exact C.fixedComponent_ncard_eq hs ω
  change ‖∫ ω, latticePhase θ (C.fixedInteriorCount seed ω) ∂siteLaw p‖ =
    ‖shellCharacteristic (measuredShellMass (siteLaw p) Set.univ X.volume) θ‖
  rw [measuredShellCharacteristic_eq MeasurableSet.univ
    (C.fixedCircuitSelection_volume_measurable ht h henv hs) θ,hu,setIntegral_univ]
  change ‖∫ ω, latticePhase θ (C.fixedInteriorCount seed ω) ∂siteLaw p‖ =
    ‖∫ ω, latticePhase θ (X.volume ω).toNat ∂siteLaw p‖
  have H : (fun ω : Config => latticePhase θ (X.volume ω).toNat) =
      fun ω => latticePhase θ C.boundary.ncard * latticePhase θ (C.fixedInteriorCount seed ω) :=
    funext fun ω => (congrArg (latticePhase θ) (he ω)).trans (latticePhase_add θ _ _)
  rw [H,integral_const_mul, norm_mul, norm_latticePhase, one_mul]

#print axioms fixedInterior_characteristic_norm_eq
end AnnularCandidate
end KiwiLean.R404.Triangular
