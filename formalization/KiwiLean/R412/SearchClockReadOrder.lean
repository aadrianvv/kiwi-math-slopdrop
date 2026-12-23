import KiwiLean.R412.GlobalSmallBall

/-! Any complete input vertex listing gives *the same shortest-path
pseudometrics*, although the chosen Bellman paths and the first violated
row can differ. This is the invariant actually used by the geometric
clock. It justifies a printed input-vertex array in place of a classical
order without asserting equality of the two optimization trajectories. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
open Finset
noncomputable section
namespace KiwiLean.R412.Adaptive.PathData
variable {X : Type} {m N : ℕ} {d : Coordinates X m} {xs : List X} {y : Point m}
  (P : PathData d xs N y) (ys : List X) (all : ∀ x, x ∈ ys)

include P all in
theorem relist : PathData d ys N y :=
  ⟨all,P.positive,P.symmetric_base,P.symmetric_extra⟩

theorem relist_path [Fintype X] [DecidableEq X] (c : ℕ → X) (h : ℕ) :
    (P.relist ys all).path c h = P.path c h := by
  let k := min h N
  let H : k ≤ N := min_le_right ..
  let A := (P.relist ys all).network c k H
  let B := P.network c k H
  have dist (u v : X) : A.length u v = B.length u v :=
    le_antisymm (A.minimal (B.legal u v)) (B.minimal (A.legal u v))
  apply PseudoMetricSpace.ext
  exact congrArg Dist.mk (funext fun u => funext fun v => congrArg Rat.cast (dist u v))

end KiwiLean.R412.Adaptive.PathData

namespace KiwiLean.R412.Bump.Clock
open Adaptive
variable {X I : Type} {M N m : ℕ} (C : Clock X I M N m) (ys : List X) (all : ∀ x, x ∈ ys)

def relist : Clock X I M N m :=
  { C with vertices := ys, data := C.data.relist ys all }

theorem relist_input : (C.relist ys all).Input ↔ C.Input := by
  constructor <;> intro H <;>
    exact ⟨H.hm,H.count,H.hb,H.hb',H.hk,H.hs,H.radix_eq,H.base_pay,H.extra_pay,H.suppression⟩

variable [Fintype X] [DecidableEq X] (W : History X M)

theorem relist_level (h : ℕ) : (C.relist ys all).level W h = C.level W h := by
  have paths := funext fun t => C.data.relist_path ys all (W.tower.centres h t W.tower.fallback) h
  unfold level
  congr 1

theorem relist_delta (h : ℕ) : (C.relist ys all).delta W h = C.delta W h := by
  unfold delta
  rw [C.relist_level ys all W h]
  rfl

theorem relist_complete : (C.relist ys all).Complete W ↔ C.Complete W := by
  have Hd := funext (C.relist_delta ys all W)
  constructor
  · intro H
    exact ⟨Hd ▸ H.carriers,fun h hh => (H.next h hh).trans (C.relist_delta ys all W h),
      fun h hh => C.relist_level ys all W h ▸ H.valid h hh⟩
  intro H
  exact ⟨Hd.symm ▸ H.carriers,fun h hh => (H.next h hh).trans (C.relist_delta ys all W h).symm,
    fun h hh => (C.relist_level ys all W h).symm ▸ H.valid h hh⟩

omit [DecidableEq X] in
theorem relist_passing : (C.relist ys all).Passing W ↔ C.Passing W := Iff.rfl

#print axioms PathData.relist_path
#print axioms relist_complete
#print axioms relist_passing
end KiwiLean.R412.Bump.Clock
