import KiwiLean.ClumsyPacking.AuditA4Fibers

namespace KiwiLean.AuditA4
open SimpleGraph

theorem acyclic_no_square {V : Type*} {A : SimpleGraph V} (hA : A.IsAcyclic)
    {a b c d : V} (hab : A.Adj a b) (hbd : A.Adj b d)
    (hac : A.Adj a c) (hcd : A.Adj c d) (had : a≠d) (hbc : b≠c) : False := by
  let p : A.Walk a d := .cons hab (.cons hbd .nil)
  let q : A.Walk a d := .cons hac (.cons hcd .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hab.ne,hbd.ne,had]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hac.ne,hcd.ne,had]
  have H := (hA.subsingleton_path a d).elim (⟨p,hp⟩ : A.Path a d) ⟨q,hq⟩
  have E := congrArg (fun w : A.Path a d => w.val.support) H
  exact hbc (by simpa [p,q] using E)

variable {k N : ℕ} [NeZero N]

theorem lattice_fiber_displacement (C : Shape k) (hBig : 2*(2*((k:ℤ)-1)+1)<(N:ℤ))
    {e : Point} (he : unitStep e) (u : FiberPair (treeLabel N C) (treeLabel N C) (reducePoint N e)) :
    u.val.1.val-u.val.2.val=e := by
  have HR : (0:ℤ)≤2*((k:ℤ)-1) := by
    have H := shape_inBox C u.val.1
    have H₀ := abs_nonneg u.val.1.val.1
    linarith [H.1]
  apply eq_of_reduce_eq_inBox (N:=N) (R:=2*((k:ℤ)-1)+1) hBig
  · have H := inBox_sub (shape_inBox C u.val.1) (shape_inBox C u.val.2)
    exact ⟨H.1.trans (by linarith),H.2.trans (by linarith)⟩
  · have H := unitStep_inBox he
    exact ⟨H.1.trans (by linarith),H.2.trans (by linarith)⟩
  · rw [map_sub]
    exact u.prop

theorem sync_fiber_parallel_steps (C : Shape k) (hBig : 2*(2*((k:ℤ)-1)+1)<(N:ℤ))
    (hTree : cellGraph C.cells=shapeTree C) {e : Point} (he : e=east ∨ e=north)
    {u v : FiberPair (treeLabel N C) (treeLabel N C) (reducePoint N e)}
    (huv : (syncGraph (shapeTree C) (shapeTree C) (treeLabel N C) (treeLabel N C)
      (reducePoint N e)).Adj u v) :
    v.val.2.val-u.val.2.val=e ∨ v.val.2.val-u.val.2.val= -e := by
  have hu : unitStep e := he.elim Or.inl (fun h => Or.inr (Or.inl h))
  have U := lattice_fiber_displacement C hBig hu u
  have V := lattice_fiber_displacement C hBig hu v
  have hA : (shapeTree C).Adj u.val.2 u.val.1 := by rw [← hTree]; change unitStep _; rw [U]; exact hu
  have hB : (shapeTree C).Adj v.val.2 v.val.1 := by rw [← hTree]; change unitStep _; rw [V]; exact hu
  have hX : unitStep (v.val.2.val-u.val.2.val) := shapeTree_le C huv.2
  have fU := congrArg Prod.fst U
  have fV := congrArg Prod.fst V
  have sU := congrArg Prod.snd U
  have sV := congrArg Prod.snd V
  rcases he with rfl|rfl <;> rcases hX with H|H|H|H
  all_goals try (first | exact Or.inl H | exact Or.inr H)
  all_goals
    exfalso
    refine acyclic_no_square (shapeTree_isTree C).isAcyclic hA huv.1 huv.2 hB ?_ ?_
    all_goals
      intro h
      have fH := congrArg (fun a : ↥C.cells => a.val.1) h
      have sH := congrArg (fun a : ↥C.cells => a.val.2) h
      dsimp only at fH sH
      have fX := congrArg Prod.fst H
      have sX := congrArg Prod.snd H
      norm_num [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,east,north] at fU fV sU sV fX sX
      omega

#print axioms sync_fiber_parallel_steps
end KiwiLean.AuditA4
