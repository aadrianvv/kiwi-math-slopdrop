import KiwiLean.R412.HaloBFS
import KiwiLean.R412.RationalRadius

/-!
# R412: the exact rational projection table from graph distances

The end names come from the same site tables used in the LP.
Every number in the untrimmed radial table is calculated by
the executable masked-graph search. The proof covers *all*
arguments, not only the support.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace KiwiLean.R412.Bump.Exact.Tables
open Adaptive Routing Stretch.Cone.Run

variable {X I B L E : Type*} [Fintype X] [DecidableEq X] {N m : ℕ} {n : E → ℕ}
    (T : Tables X I L E N m n)

def haloRaw (g : Adj X) (mask : E → Finset X) (r : ℕ) :=
  T.project (fun e => haloTable g (mask e) r (T.left e))

namespace Matches

variable [Fintype L] [DecidableEq L] {aux : X → Prop} {b : ℝ}
    {S : Sheet X I B L E N} {J : S.Columns ↪ Fin m}
    {T : Tables X I L E N m S.steps} (H : T.Matches J aux b)

include H

theorem haloRaw_eq {G : SimpleGraph X} {g : Adj X} (hg : Represents g G)
    {r : ℕ} {D R : ℝ} (A : E → HaloAxis G D R) (hr : (r:ℝ) = R)
    {mask : E → Finset X} (hc : ∀ e, (mask e : Set X) = (A e).core)
    (hl : ∀ e, (S.ruler e).left = (A e).left)
    (hu : ∀ e, (S.ruler e).right = (A e).right)
    (ha : ∀ e x, (S.ruler e).ρ x = (A e).projection.ρ x)
    (e : E) (x : X) :
    (T.haloRaw g mask r e x : ℝ) = (S.ruler e).ρ x := by
  have hm (e : E) (x y : X) :
      (haloTable g (mask e) r (T.left e) x y:ℝ) = pdist (A e).metric x y := by
    rw [H.left,hl]
    exact halo_computes hg _ (hc e) hr x y
  rw [haloRaw,H.project_eq hm,ha,hl,hu]
  rfl

end Matches
end KiwiLean.R412.Bump.Exact.Tables
