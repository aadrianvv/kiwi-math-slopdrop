import KiwiLean.R404.FiveExterior

/-! Preserve all five exterior arms and all four central spokes when
a tube of one colour is resampled monotonically. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Function Nolin.Gates Clock ArmMenger RectPivotal
open scoped Classical

variable {n R m h N : ℕ} {u : Fin 5 → Site} {z : Site} (P : Branch z R m h N u)

theorem Branch.maintain : P.maintains (landing n z R m h u ∩ nucleus z h) := by
  intro ω ν s yes up same
  obtain ⟨⟨A,π,perm,near⟩,x,hx,op,core⟩ := yes
  have strip (i : Bool) (y : Site) (hy : y ∈ innerStrip x h i)
      (col : ω y = !i) : ν y = !i := by
    by_cases eq : i = s
    · subst i
      exact up y col
    have out : y ∉ tube (P.pool s) h := by
      intro hit
      obtain ⟨j,hj,tj⟩ := P.mem_pool.mp hit
      have inv : kind j = i := hj.trans (by cases i <;> cases s <;> simp_all)
      exact disjoint_left.mp (P.protect j x hx) tj (inv.symm ▸ hy)
    exact (same out).symm.trans col
  have fixed : ν x = true := by
    refine (same ?_).symm.trans op
    intro hit
    obtain ⟨j,_,tj⟩ := P.mem_pool.mp hit
    exact (P.room j tj).2 hx
  have transfer (i : Fin 5) (y : Site) (hy : y ∈ A.region i) : ν y = kind i := by
    by_cases live : y ∈ tube (P.pool s) h
    · obtain ⟨j,hj,tj⟩ := P.mem_pool.mp live
      have eq : π j = i := by
        by_contra miss
        have low : R ≤ latticeDist z y := by
          rcases A.outer _ hy with e|out
          · rw [e,A.edge]
          exact (lt_of_not_ge (show ¬latticeDist z y ≤ R from out)).le
        have sep := A.apart _ _ miss _ (A.road _).target_mem (by rw [A.edge];omega) _ hy
        have bound := P.localize j y tj low
        have dist := latticeDist_triangle (A.hit (π j)) (u j) y
        rw [latticeDist_comm (A.hit (π j)) (u j)] at dist
        have d : latticeDist (u j) (A.hit (π j)) ≤ h := near j
        omega
      have e : kind i = !s := eq ▸ (perm j).trans hj
      exact (up y ((A.colour i y hy).trans e)).trans e.symm
    exact (same live).symm.trans (A.colour i y hy)
  let B : Outer n z R m ν :=
    ⟨A.region,A.wall,A.hit,A.side,A.edge,A.board,transfer,A.outer,A.road,A.apart,A.separate⟩
  refine ⟨⟨B,π,perm,near⟩,x,hx,fixed,pair_mono core.1 ?_,
    pair_mono (ω:=Nolin.Gates.exchange (shiftConfig x ω)) (ν:=Nolin.Gates.exchange (shiftConfig x ν)) core.2 ?_⟩
  · intro y xx xy col
    apply strip false (x+y) _ col
    simp only [innerStrip,mem_ofPred_eq,latticeDist,siteRadius,add_sub_cancel_left,Bool.false_eq_true,
      ite_false]
    omega
  intro y xx xy col
  change (!ω (x+(y.2,y.1))) = true at col
  change (!ν (x+(y.2,y.1))) = true
  rw [Bool.not_eq_true'] at col ⊢
  apply strip true (x+(y.2,y.1)) _ col
  simp only [innerStrip,mem_ofPred_eq,latticeDist,siteRadius,add_sub_cancel_left,ite_true]
  omega

#print axioms Branch.maintain
end KiwiLean.R404.Triangular.Five
