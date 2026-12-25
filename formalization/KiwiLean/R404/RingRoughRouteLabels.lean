import KiwiLean.R404.RingRoughRouteSectors

/-! All four cut routes have strictly increasing sector labels on
the same two-row good event used for the monochromatic gate relays. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates
open scoped Classical

variable {l r h s : ℕ} {R : ℝ} {u : Config} {A : Routes R s u}

theorem Routes.remote (A : Routes R s u) (scale : RoadScale l r h s R) (i : Fin 4) :
    2*(l*r)+h+3 < latticeDist 0 (A.last i) :=
  scale.far (by linarith only [A.far i,adjacent_euclideanRadius_le (A.edge i)])

theorem CutRoutes.labels (C : CutRoutes A (l*r)) (scale : RoadScale l r h s R)
    (clear : good l r h u) :
    ∃ L : Fin 4 → Fin (8*l), StrictMono L ∧ ∀ i, C.x i ∈ sector r (L i) := by
  have size : 2 ≤ l*r := by have := scale.gap; omega
  choose L label using fun i => sector_mem scale.pos size (C.rim i)
  refine ⟨L,Fin.strictMono_iff_lt_succ.mpr ?_,label⟩
  have colored (i : Fin 4) (z : Site) (hz : z ∈ C.path i) :
      u z = parityColor C.phase i :=
    (A.color _ _ (C.sub i hz)).trans (C.colors i)
  intro k
  rcases lt_trichotomy (L k.castSucc) (L k.succ) with lt | eq | gt
  · exact lt
  · let c := rowPoint l r (L k.castSucc)
    have mem : c ∈ row l r := row_mem.mpr ⟨_,rfl⟩
    have d := row_dist mem
    have start (i) : A.start i ∉ boxAround c h := by
      intro hx
      have := Corridor.lower hx
      have := A.rim i
      have := scale.low
      omega
    have stop (i) : A.last i ∉ boxAround c h := by
      intro hx
      have := upper hx
      have := A.remote scale i
      omega
    have contact : C.x k.succ ∈ gate r c := by
      unfold c
      rw [eq]
      exact sector_near size (label k.succ)
    have same := transit_color (C.simple k.castSucc) (C.simple k.succ)
      (colored _) (colored _) scale.fine (start _) (stop _) (C.leg k.castSucc).1.1
      (sector_near size (label _)) (start _) (stop _) (C.leg k.succ).1.1 contact
      (clear c (Finset.mem_union_left _ mem) _)
    exfalso
    fin_cases k <;> cases b : C.phase <;> simp [b,parityColor] at same
  exact False.elim ((C.order Fin.castSucc_lt_succ).not_ge
    (sector_order (label _) (label _) gt).le)

#print axioms CutRoutes.labels
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
