import KiwiLean.R404.RingRoughRasterSnapshot

/-! A simple through path has two disjoint branches at each intervening
contact. On the good gate event, all such transits in any one gate
must therefore have the same colour. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Clock GPSLocal GPSLocal.Splice GPSMarks ArmMenger
open scoped Classical

variable {U V A : Set Site} {c x y z u v w : Site} {r h : ℕ}

theorem Simple.bundle (path : Simple U x y) (sub : U ⊆ A) (step : r+1 ≤ h)
    (outX : x ∉ boxAround c h) (outY : y ∉ boxAround c h) (hz : z ∈ U)
    (hit : z ∈ boxAround c r) :
    Nonempty (ColorArmBundle (Fin 2) (fun _ => A) c (r+1) h) := by
  obtain ⟨P,off⟩ := path.pair step outX outY hz hit
  refine ⟨⟨fun i => (P i).region,fun i => (P i).source,fun i => (P i).target,?_,
    fun i => (P i).sub.trans (inter_subset_inter sub Subset.rfl),fun i => (P i).start,
    fun i => (P i).stop,fun i => (P i).path⟩⟩
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact off | exact off.symm

theorem transit_color {ω : Config} {a b : Bool} (one : Simple U x y) (two : Simple V u v)
    (ca : ∀ i ∈ U, ω i = a) (cb : ∀ i ∈ V, ω i = b) (step : r+2 ≤ h)
    (ox : x ∉ boxAround c h) (oy : y ∉ boxAround c h) (oz : z ∈ U) (near : z ∈ boxAround c r)
    (ou : u ∉ boxAround c h) (ov : v ∉ boxAround c h) (ow : w ∈ V) (here : w ∈ boxAround c r)
    (safe : ¬shellArms 2 (matching ω a) c (r+2) h) : a = b := by
  by_contra ne
  have bright : U ⊆ openSites (matching ω a) := by rw [match_sites]; exact fun i hi => ca i hi
  have dark : V ⊆ {i | matching ω a i = false} := by
    intro i hi
    have eq := cb i hi
    cases a <;> cases b <;> simp_all [matching,KiwiLean.R398.flipColors]
  obtain ⟨A⟩ := one.bundle bright (by omega) ox oy oz near
  obtain ⟨B⟩ := two.bundle dark (by omega) ou ov ow here
  exact safe ⟨annularJoin (recut A (by omega) step) (recut B (by omega) step)⟩

#print axioms transit_color
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
