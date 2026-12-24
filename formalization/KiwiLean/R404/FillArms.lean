import KiwiLean.R404.FillMove

/-! # Replacing a disk preserves importance at every other marked site

A second mark can lie well inside the test square. In this case carry
both the connections and the separation of the two opposite sectors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}

def domain (j : Site) (t : ℕ) (u : Config) (a : Bool) :=
  {z | z∈boxAround j t ∧ z≠j ∧ u z=a}

theorem domain_walk :
    Walk (domain j t u a) (j+x) (j+y) ↔ Walk (patchSites t (shiftConfig j u) a) x y := by
  have eq : (fun z : Site => j+z) ⁻¹' domain j t u a = patchSites t (shiftConfig j u) a := by
    ext z
    simp [domain,patchSites,boxAround,origin_dist_moved,shiftConfig]
  rw [shifted_walk (domain j t u a) j,eq,neg_add_cancel_left,neg_add_cancel_left]

theorem Move.patch (H : Move i r s u v) (far : s+1 < latticeDist i j)
    (inner : latticeDist i j + s < t)
    (hx : s ≤ latticeDist i (j+x)) (hy : s ≤ latticeDist i (j+y)) :
    Walk (patchSites t (shiftConfig j u) a) x y ↔
      Walk (patchSites t (shiftConfig j v) a) x y := by
  rw [← domain_walk, ← domain_walk]
  have local_eq (w : Config) (z : Site) (hz : z ∈ boxAround i s) :
      z ∈ domain j t w a ↔ w z = a := by
    have d : latticeDist i z ≤ s := hz
    have e := latticeDist_triangle j i z
    rw [latticeDist_comm j i] at e
    exact ⟨fun h => h.2.2,fun h => ⟨show latticeDist j z ≤ t by omega,by rintro rfl;omega,h⟩⟩
  apply H.walk _ (local_eq u) (local_eq v) hx hy
  intro z hz
  simp only [domain,mem_ofPred_eq,H.same hz]

theorem Move.other (H : Move i r s u v) (far : s+1 < latticeDist i j)
    (gap : latticeDist i j + s < t ∨ t+s < latticeDist i j)
    (hit : physicalArms j t u) : physicalArms j t v := by
  rcases gap with inner|outer
  · obtain ⟨A,loc⟩ := hit
    let seed (n : Fin 4) := neighbor (A.direction n)
    let c (n : Fin 4) := parityColor A.first n
    let P (n : Fin 4) := {z | Walk (patchSites t (shiftConfig j v) (c n)) (seed n) z}
    have start (n : Fin 4) : s ≤ latticeDist i (j+seed n) := by
      have d := latticeDist_triangle i (j+seed n) j
      rw [latticeDist_comm (j+seed n) j,origin_dist_moved] at d
      have e : latticeDist 0 (seed n) ≤ 1 := adjacent_latticeDist_le_one (neighbor_adjacent _)
      omega
    refine ⟨⟨A.direction,A.ordered,A.first,P,?_,fun _ _ h => (Walk.target_mem h).2,?_⟩,
      fun _ _ h => (Walk.target_mem h).1⟩
    · intro l m lm
      refine disjoint_left.mpr fun z yl ym => ?_
      have eq : c l = c m := (Walk.target_mem yl).2.2.symm.trans (Walk.target_mem ym).2.2
      have path : Walk (patchSites t (shiftConfig j v) (c l)) (seed l) (seed m) :=
        Walk.trans yl (eq ▸ (Walk.symm ym))
      exact opposite_clusters A lm eq ((H.patch far inner (start l) (start m)).mpr path)
    · intro n
      obtain ⟨y,fy,W⟩ := A.reaches n
      have endpt : s ≤ latticeDist i (j+y) := by
        have d := latticeDist_triangle j i (j+y)
        rw [latticeDist_comm j i,origin_dist_moved] at d
        have e : latticeDist 0 y = t := fy
        omega
      have U := (H.patch (a:=c n) far inner (start n) endpt).mp
        (W.mono (V:=patchSites t (shiftConfig j u) (c n)) fun z hz => ⟨loc n hz,A.colored n z hz⟩)
      exact ⟨y,fy,(U.restrict_of_component (V:=P n) (fun _ hz => hz)).mono inter_subset_right⟩
  · refine (physical_congr ?_).mp hit
    intro z hz
    apply H.same
    have wide := H.wide
    have d : latticeDist j z ≤ t := hz.1
    have e := latticeDist_triangle i z j
    rw [latticeDist_comm z j] at e
    change ¬latticeDist i z ≤ r
    omega

theorem Change.patch (H : Change i r s u v) (far : s+1 < latticeDist i j)
    (inner : latticeDist i j + s < t)
    (hx : s ≤ latticeDist i (j+x)) (hy : s ≤ latticeDist i (j+y)) :
    Walk (patchSites t (shiftConfig j u) a) x y ↔
      Walk (patchSites t (shiftConfig j v) a) x y :=
  H.move.patch far inner hx hy

theorem Change.other (H : Change i r s u v) (far : s+1 < latticeDist i j)
    (gap : latticeDist i j + s < t ∨ t+s < latticeDist i j)
    (hit : physicalArms j t u) : physicalArms j t v :=
  H.move.other far gap hit

#print axioms Change.other
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
