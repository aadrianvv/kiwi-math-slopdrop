import KiwiLean.R404.CorridorCut
import KiwiLean.R404.ShellIteration

/-! # A gate admits at most one long component outside a four-arm event

Two points of a small box linked to distant sites of one color
are joined locally, unless two disjoint arms of each color cross
the surrounding annulus. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open scoped Classical Topology
open ArmMenger

variable {U : Set Site} {x y a b z u c : Site} {r t : ℕ} {w : Config}

private theorem cap (small : r ≤ t) (hx : x ∈ boxAround c r) (ha : a ∉ boxAround c (t+1))
    (p : Walk (openSites w) x a) :
    ∃ z ∉ boxAround c t, Walk (openSites w ∩ boxAround c (t+1)) x z := by
  obtain ⟨z,e,h⟩ := walk_first_hit_radius_prefix p
    ((show latticeDist c x ≤ r from hx).trans (small.trans (Nat.le_succ _))) ha
  exact ⟨z,fun hz => (show ¬latticeDist c z ≤ t by omega) hz,h⟩

private theorem component (small : r ≤ t) (hx : x ∈ boxAround c r)
    (out : z ∉ boxAround c t) (p : Walk U x z) :
    Nonempty (Branch {v | Walk U x v} c r t) := by
  have act : Walk {v | Walk U x v} x z :=
    (p.restrict_of_component (V:={v | Walk U x v}) (fun _ q => q)).mono inter_subset_right
  obtain ⟨y,e,h⟩ := walk_first_hit_radius_prefix act ((show latticeDist c x ≤ r from hx).trans small) out
  exact ⟨⟨_,x,y,Subset.rfl,hx,e,h⟩⟩

theorem join_gate (step : r+2 ≤ t) (hx : x ∈ boxAround c r) (hy : y ∈ boxAround c r)
    (ha : a ∉ boxAround c (t+1)) (hb : b ∉ boxAround c (t+1))
    (p : Walk (openSites w) x a) (q : Walk (openSites w) y b)
    (safe : ¬shellArms 2 w c (r+2) t) :
    Walk (openSites w ∩ boxAround c (t+1)) x y := by
  by_contra miss
  obtain ⟨z,hz,wz⟩ := cap (by omega) hx ha p
  obtain ⟨u,hu,wu⟩ := cap (by omega) hy hb q
  obtain ⟨D⟩ := closed_pair_bundle
    (twoClosedArms_of_no_shortcut (by omega) (Nat.le_succ _) hx hy wz wu hz hu miss)
  obtain ⟨P⟩ := component (by omega) hx hz wz
  obtain ⟨Q⟩ := component (by omega) hy hu wu
  have dis : Disjoint P.region Q.region := Set.disjoint_left.mpr fun v l h =>
    miss ((show Walk _ x v from (P.sub l).1).trans (Walk.symm (Q.sub h).1))
  have pair : Nonempty (ColorArmBundle (Fin 2) (fun _ => openSites w) c r t) := by
    refine ⟨⟨![P.region,Q.region],![P.source,Q.source],![P.target,Q.target],?_,?_,?_,?_,?_⟩⟩
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact dis | exact dis.symm
    · intro i
      fin_cases i
      · exact fun _ h => ⟨(Walk.target_mem (P.sub h).1).1,(P.sub h).2⟩
      exact fun _ h => ⟨(Walk.target_mem (Q.sub h).1).1,(Q.sub h).2⟩
    · intro i;fin_cases i
      · exact P.start
      exact Q.start
    · intro i;fin_cases i
      · exact P.stop
      exact Q.stop
    intro i;fin_cases i
    · exact P.path
    exact Q.path
  obtain ⟨A⟩ := pair
  exact safe ⟨annularJoin (recut A (by omega) step) (recut D (by omega) step)⟩

def matching (w : Config) (d : Bool) := if d then w else KiwiLean.R398.flipColors w

theorem match_sites (w : Config) (d : Bool) : openSites (matching w d) = {x | w x = d} := by
  ext z
  change matching w d z = true ↔ w z = d
  cases d <;> simp [matching,KiwiLean.R398.flipColors]

#print axioms join_gate
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
