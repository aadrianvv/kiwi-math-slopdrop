import KiwiLean.R412.ClockInputGrid
import KiwiLean.R412.ClockTableBits
import KiwiLean.R412.ClockTape

/-!
# R412: the bit size at each stage of the actual adaptive clock

Every successful prefix of every tape has bounded precision. The
next distance calculation is bounded for *all* colorings, whether
or not the subsequent carrier test accepts, so a failed draw is
covered too. There is no metric or feasibility assumption.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact.Kit
open Adaptive PrivateGrid

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m b d h T : ℕ}
    {Q : Kit X I M N m} {hm : 0 < M} {S : Stage X M} {x : X}

def mag (Q : Kit X I M N m) (b : ℕ) := reachBits (b+Fintype.card X) Q.labels.labels.card
def memory (Q : Kit X I M N m) (d b : ℕ) (S : Stage X M) (h : ℕ) :=
  ∀ u v, MeshRat (d*d) (Q.mag b+h) (S.previous u v)

theorem RawGrid.transition (H : Q.RawGrid d b) (hh : h ≤ N) (hs : Q.memory d b S h)
    (c : Colors X (Cell X M) M) (u v : X) :
    MeshRat (d*d) (Q.mag b+h+1) (Q.table S h c u v) := by
  rw [table,square_eq H.cover]
  exact Layer.dist_grid (Q := Q.atLevel S h) (R := Q.labels) (j := h)
    (H.path_grid S.tower h) (H.theta.mono (Nat.le_add_right ..))
    ((H.scale h hh).mono (Nat.le_add_right ..))
    (fun x y => (H.profile h hh x y).mono (Nat.le_add_right ..))
    hs c S.tower.fallback Q.cap u v

lemma RawGrid.step_grid (H : Q.RawGrid d b) (hh : h ≤ N) (hs : Q.memory d b S h)
    {w : Deal X M T} {R : Stage X M} (he : Q.step hm S h w = some R) :
    Q.memory d b R (h+1) := by
  obtain ⟨c,_,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp he
  exact H.transition hh hs c

theorem RawGrid.tape_grid (H : Q.RawGrid d b) (hh : h ≤ N+1) {w : Fin h → Deal X M T}
    (he : evolve (Q.step hm) (Stage.start x hm) h w = some S) :
    Q.memory d b S h :=
  evolve_spec (R := Q.memory d b) (N := N+1) (fun _ _ => MeshRat.zero)
    (fun _ _ hj hr _ _ hu => H.step_grid (Nat.le_of_lt_succ hj) hr hu) hh he

def metricBits (n M N m l b : ℕ) :=
  let D := denomBits n M N m b
  D + D + (reachBits (radixBits M b+n) l + N + 1)

theorem InputBits.prefix_short (H : Q.InputBits b) (hh : h ≤ N+1)
    {w : Fin h → Deal X M T} (he : evolve (Q.step hm) (Stage.start x hm) h w = some S)
    (u v : X) :
    Short (metricBits (Fintype.card X) M N m Q.labels.labels.card b) (S.previous u v) := by
  obtain ⟨d,hd,hb,hg⟩ := H.common_grid
  have hh' := hg.tape_grid hh he u v
  exact (hh'.mono (Nat.add_le_add_left hh _ |>.trans_eq (Nat.add_assoc ..).symm)).short
    (Nat.mul_pos hd hd) ((Nat.mul_le_mul hb hb).trans_eq (pow_add ..).symm)

theorem InputBits.table_short (H : Q.InputBits b) (hh : h ≤ N)
    {w : Fin h → Deal X M T} (he : evolve (Q.step hm) (Stage.start x hm) h w = some S)
    (c : Colors X (Cell X M) M) (u v : X) :
    Short (metricBits (Fintype.card X) M N m Q.labels.labels.card b) (Q.table S h c u v) := by
  obtain ⟨d,hd,hb,hg⟩ := H.common_grid
  have hh' := hg.transition hh (hg.tape_grid (Nat.le.step hh) he) c u v
  exact (hh'.mono (Nat.add_le_add_right (Nat.add_le_add_left hh _) 1)).short
    (Nat.mul_pos hd hd) ((Nat.mul_le_mul hb hb).trans_eq (pow_add ..).symm)

#print axioms RawGrid.tape_grid
#print axioms InputBits.prefix_short
#print axioms InputBits.table_short
end KiwiLean.R412.Bump.Exact.Kit
