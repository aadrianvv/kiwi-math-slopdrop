import KiwiLean.R398.KSHexTrace

/-!
# Disjoint exterior components of a through star

Two midpoints in the same exterior component could reach both
prescribed end marks. After toggling the corresponding central
wire, uniqueness of the partner forbids this. The central vertex
itself is isolated by removal of all three wires.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Star

open Set
open scoped Classical
noncomputable section

variable {V E : Type*} {g : HalfGraph V E} {v : V} {m : Fin 3 → V}
  (S : Star g v m) (σ : E → ZMod 2)

def branch (i : Fin 3) : Set V := {x | (g.selected (S.erase σ)).Reachable (m i) x}

theorem branch_root (i : Fin 3) : m i ∈ S.branch σ i := SimpleGraph.Reachable.rfl

theorem branch_off (i : Fin 3) : v ∉ S.branch σ i := by
  intro hit
  obtain ⟨p⟩ := SimpleGraph.Reachable.symm hit
  cases p with
  | nil => exact S.mid_ne_center i rfl
  | cons ad _ =>
    obtain ⟨e,j,on⟩ := ad
    obtain ⟨k,rfl⟩ := S.exhausted e (g.joins_incident j).1
    simp [erase] at on

theorem branch_support {i : Fin 3} {y : V} (p : (g.selected (S.erase σ)).Walk (m i) y)
    (x : V) (hx : x ∈ p.support) : x ∈ S.branch σ i := (p.takeUntil x hx).reachable

variable [Fintype V] [Fintype E] {u : Fin 3 → V} (G : ∀ i, MarkGeometry g u (m i))
  (ξ : LoopFibre g (namedMarks u (m 0))) {r : Fin 3 → Fin 3}

include G in
theorem branches_disjoint (inj : Function.Injective r)
    (paths : ∀ i, (g.selected (S.erase ξ.val)).Reachable (m i) (u (r i)))
    {i j : Fin 3} (ne : i ≠ j) : Disjoint (S.branch ξ.val i) (S.branch ξ.val j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have meet : (g.selected (S.erase ξ.val)).Reachable (m i) (m j) :=
    SimpleGraph.Reachable.trans hi (SimpleGraph.Reachable.symm hj)
  have a := S.reached_anchor_after G ξ i i (r i) (paths i) .rfl
  have b := S.reached_anchor_after G ξ i j (r j) (paths j)
    (meet.mono (S.erase_selected_le_switch u 0 i ξ))
  exact ne (inj (a.symm.trans b))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Star
