import KiwiLean.R404.RingRoughGateBanks

/-! No direct contacts occur in any gate query. All terminals are
either near the central hole or precisely on the outer rim, so two
scalar clearance bounds suffice for every gate in both rows. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set RimRead GPSLocal Fill
open scoped Classical

structure Clear {k : ℕ} (f : Fin k → Site) (l r h s t L : ℕ) : Prop where
  scale : Scales l r h s t
  inner : 2*l*r+h ≤ L
  away : Pairwise fun i j => 2*L < latticeDist (f i) (f j)
  outer : ∀ i j, latticeDist (f i) (f j)+s < t ∨ t+s < latticeDist (f i) (f j)

variable {k l r h s t L : ℕ} {f : Fin k → Site}

theorem Clear.small (clear : Clear f l r h s t L) : s < L := by
  have low := clear.scale.low
  have inn := clear.inner
  rw [mul_assoc] at inn
  omega

theorem Clear.apart (clear : Clear f l r h s t L) :
    Pairwise fun i j => 2*s+1 < latticeDist (f i) (f j) := by
  intro i j ne
  exact lt_trans (by have := clear.small; omega : 2*s+1 < 2*L) (clear.away ne)

theorem Clear.connected (clear : Clear f l r h s t L) (j i : Fin k) :
    ∀ x ∈ patch f s (window s t (f j)) i, ∀ y ∈ patch f s (window s t (f j)) i,
      Walk (patch f s (window s t (f j)) i) x y := by
  intro x hx y hy
  by_cases same : j = i
  · subst j
    exact (hx.1.2 hx.2).elim
  have low := clear.apart same
  exact punctured_paint_connected (by omega : s+s < latticeDist (f j) (f i)) hx hy

theorem Clear.off (clear : Clear f l r h s t L) (idx : GateIndex l) (j i : Fin k) :
    Disjoint (patch f s (window s t (f j)) i)
      (translated (f j) (firstBank r idx) ∪ translated (f j) (nextBank r s t idx)) := by
  apply disjoint_left.mpr
  intro z hz close
  have rad : latticeDist (f j) z ≤ L ∨ latticeDist (f j) z = t := by
    change z ∈ (fun x => f j+x) '' (firstBank r idx) ∪ (fun x => f j+x) '' (nextBank r s t idx) at close
    rw [← image_union] at close
    obtain ⟨x,hx,rfl⟩ := close
    rw [origin_dist_moved]
    exact (gate_bank_radius clear.scale idx hx).imp_left fun a => a.trans clear.inner
  by_cases same : j = i
  · subst j
    exact hz.1.2 hz.2
  have low := clear.away same
  have small := clear.small
  have near : latticeDist (f i) z ≤ s := hz.2
  have up := latticeDist_triangle (f j) (f i) z
  have dn := latticeDist_triangle (f j) z (f i)
  rw [latticeDist_comm z (f i)] at dn
  have outside := clear.outer j i
  omega

#print axioms Clear.connected
#print axioms Clear.off
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
