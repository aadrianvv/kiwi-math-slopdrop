import KiwiLean.R398.WiredCore
import KiwiLean.R404.TriangularContourBoxes

/-!
# Agreement inside a common wired white circuit

The exterior exploration need not agree away from the circuit. Every
edge exiting the interior ends at a wired site; this alone determines
the wired set inside and confines the surviving origin component.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set
noncomputable section

structure Shield (I U : Set Site) (ω : Config) : Prop where
  center : 0 ∈ I
  sub : I ⊆ U
  exit : ∀ {x y}, x ∈ I → adjacent x y → y ∉ I → y ∈ wired U ω

def WiredCircuit (C : LatticeCycle) (U : Set Site) (ω : Config) : Prop :=
  C.Surrounds 0 ∧ C.inside 0 ⊆ U ∧ C.vertices ⊆ openSites ω ∧
    ∃ x ∈ C.vertices, x ∈ wired U ω

theorem WiredCircuit.shield {C : LatticeCycle} {U : Set Site} {ω : Config}
    (h : WiredCircuit C U ω) : Shield (C.inside 0) U ω := by
  obtain ⟨sur,sub,white,x,xC,wire⟩ := h
  refine ⟨C.center_mem_inside sur.1,sub,?_⟩
  intro t y ht e out
  have yC := C.adjacent_leave_inside ht e out
  exact wired_append wire ((C.walk_vertices xC yC).mono
    (show C.vertices ⊆ openSites ω ∪ Uᶜ from fun _ hs => Or.inl (white hs)))

namespace Shield

variable {I U V : Set Site} {ω ν : Config}

theorem wire (s : Shield I U ω) {x : Site} (hx : x ∈ I) :
    x ∈ wired U ω ↔
      ∃ t ∈ I, Walk (openSites ω ∩ I) x t ∧ ∃ q ∉ I, adjacent t q := by
  constructor
  · rintro ⟨y,out,w⟩
    obtain ⟨t,tm,w',e⟩ := walk_to_exit hx (walk_reverse w) (fun h => out (s.sub h))
    refine ⟨t,tm,w'.mono ?_,e⟩
    exact fun _ h => ⟨h.1.resolve_right (fun k => k (s.sub h.2)),h.2⟩
  · rintro ⟨t,tm,w,q,qm,e⟩
    have tw := wired_step (s.exit tm e qm) (adjacent_symm e) w.target_mem.1
    exact wired_append tw ((walk_reverse w).mono fun _ h => Or.inl h.1)

theorem one_arm (s : Shield I U ω) : BoundaryArm U ω ↔ BoundaryArm I ω :=
  (boundary_iff_wired (s.sub s.center)).trans (s.wire s.center)

theorem core_inside (s : Shield I U ω) : core U ω ⊆ I := by
  intro x hx
  by_contra out
  obtain ⟨t,tm,w,q,qm,e⟩ := walk_to_exit s.center (show Walk (residual U ω) 0 x from hx) out
  exact w.target_mem.1.2 q e (s.exit tm e qm)

theorem wire_agrees (s : Shield I U ω) (t : Shield I V ν)
    (same : ∀ x ∈ I, ω x = ν x) {x : Site} (hx : x ∈ I) :
    x ∈ wired U ω ↔ x ∈ wired V ν := by
  have eq : openSites ω ∩ I = openSites ν ∩ I := by
    ext z
    exact ⟨fun h => ⟨(same z h.2).symm.trans h.1,h.2⟩,fun h => ⟨(same z h.2).trans h.1,h.2⟩⟩
  rw [s.wire hx,t.wire hx,eq]

theorem residual_agrees (s : Shield I U ω) (t : Shield I V ν)
    (same : ∀ x ∈ I, ω x = ν x) {x : Site} (hx : x ∈ I) :
    x ∈ residual U ω ↔ x ∈ residual V ν := by
  have nbr (y : Site) (e : adjacent x y) : y ∈ wired U ω ↔ y ∈ wired V ν := by
    by_cases h : y ∈ I
    · exact s.wire_agrees t same h
    · exact iff_of_true (s.exit hx e h) (t.exit hx e h)
  exact ⟨fun h => ⟨mt (s.wire_agrees t same hx).mpr h.1,fun y e => mt (nbr y e).mpr (h.2 y e)⟩,
    fun h => ⟨mt (s.wire_agrees t same hx).mp h.1,fun y e => mt (nbr y e).mp (h.2 y e)⟩⟩

theorem core_agrees (s : Shield I U ω) (t : Shield I V ν)
    (same : ∀ x ∈ I, ω x = ν x) : core U ω = core V ν := by
  ext x
  constructor
  · intro h
    have w : Walk (residual U ω) 0 x := h
    exact (w.restrict_of_component (V := I) fun _ p => s.core_inside p).mono
      (show residual U ω ∩ I ⊆ residual V ν from fun _ p => (s.residual_agrees t same p.2).mp p.1)
  · intro h
    have w : Walk (residual V ν) 0 x := h
    exact (w.restrict_of_component (V := I) fun _ p => t.core_inside p).mono
      (show residual V ν ∩ I ⊆ residual U ω from fun _ p => (s.residual_agrees t same p.2).mpr p.1)

end Shield

def Agreement (U V : Set Site) (ω ν : Config) : Prop :=
  ∃ I : Set Site, Shield I U ω ∧ Shield I V ν ∧ ∀ x ∈ I, ω x = ν x

theorem common_circuit {C : LatticeCycle} {U V : Set Site} {ω ν : Config}
    (s : WiredCircuit C U ω) (t : WiredCircuit C V ν) (same : ∀ x ∈ C.inside 0, ω x = ν x) :
    Agreement U V ω ν := ⟨C.inside 0,s.shield,t.shield,same⟩

theorem Agreement.events {U V : Set Site} {ω ν : Config} (h : Agreement U V ω ν) :
    (BoundaryArm U ω ↔ BoundaryArm V ν) ∧ core U ω = core V ν := by
  obtain ⟨I,s,t,same⟩ := h
  exact ⟨s.one_arm.trans ((boundary_local same).trans t.one_arm.symm),s.core_agrees t same⟩

end
end KiwiLean.R398.Arm
