import KiwiLean.ClumsyPacking.AuditA4Interval

namespace KiwiLean.AuditA4
open SimpleGraph

variable {k N : ℕ} [NeZero N]

abbrev dir (b : Bool) : Point := if b then east else north
abbrev along (b : Bool) (x : Point) : ℤ := if b then x.1 else x.2
abbrev across (b : Bool) (x : Point) : ℤ := if b then x.2 else x.1

theorem dir_positive (b : Bool) : dir b=east ∨ dir b=north := by cases b <;> simp
theorem dir_unit (b : Bool) : unitStep (dir b) := by cases b <;> simp [unitStep]

abbrev SelfFiber (N : ℕ) (C : Shape k) (b : Bool) :=
  FiberPair (treeLabel N C) (treeLabel N C) (reducePoint N (dir b))

noncomputable def fiberDirEquiv (C : Shape k) (hBig : 2*(2*((k:ℤ)-1)+1)<(N:ℤ))
    (hTree : cellGraph C.cells=shapeTree C) (b : Bool) :
    SelfFiber N C b ≃ {a : OrientedEdge (shapeTree C) (treeRank C) //
      edgeStep (fun u : ↥C.cells => u.val) a = dir b} := by
  let D (u : SelfFiber N C b) := lattice_fiber_displacement C hBig (dir_unit b) u
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    have H : (shapeTree C).Adj u.val.2 u.val.1 := by
      rw [← hTree]
      change unitStep (u.val.1.val-u.val.2.val)
      rw [D u]
      exact dir_unit b
    have ht : treeRank C u.val.2<treeRank C u.val.1 := by
      have E := congrArg height (D u)
      rw [map_sub] at E
      have hb : height (dir b)=1 := by cases b <;> rfl
      rw [hb] at E
      exact sub_pos.mp (show 0<height u.val.1.val-height u.val.2.val by omega)
    exact ⟨⟨(u.val.2,u.val.1),H,ht⟩,D u⟩
  · intro a
    refine ⟨(a.val.val.2,a.val.val.1),?_⟩
    change reducePoint N a.val.val.2.val-reducePoint N a.val.val.1.val=_
    rw [←map_sub]
    exact congrArg (reducePoint N) a.prop
  · intro u
    exact Subtype.ext rfl
  · intro a
    exact Subtype.ext (Subtype.ext rfl)

theorem direction_run_of_saturation (C : Shape k) (b : Bool)
    (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ))
    (hBig : 2*(2*((k:ℤ)-1)+1)<(N:ℤ))
    (hSat : hCount C^2+vCount C^2+(diff (reducedCells N C) (reducedCells N C)).card=C.cells.card^2)
    (hpos : 0 < directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) (dir b)) :
    ∃ a : Point, ∀ j ≤ directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) (dir b),
      a+(j:ℤ) • dir b ∈ C.cells := by
  classical
  let m := directionCount (shapeTree C) (fun u : ↥C.cells => u.val) (treeRank C) (dir b)
  let A := syncGraph (shapeTree C) (shapeTree C) (treeLabel N C) (treeLabel N C) (reducePoint N (dir b))
  have hTree := adjacency_eq_tree_of_self_saturation C hN hBox hSat
  have HC : Fintype.card (SelfFiber N C b)=m := by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_congr (fiberDirEquiv C hBig hTree b)
  have hn : Nonempty (SelfFiber N C b) := Fintype.card_pos_iff.mp (HC.symm ▸ hpos)
  have Hcon : A.Connected := fiber_connected_of_self_saturation C hN hBox hSat _ hn
  let f (u : SelfFiber N C b) := along b u.val.2.val
  let g (u : SelfFiber N C b) := across b u.val.2.val
  have hs {u v} (h : A.Adj u v) :=
    sync_fiber_parallel_steps C hBig hTree (dir_positive b) h
  have hG (u v : SelfFiber N C b) : g u=g v := by
    obtain ⟨p⟩ := Hcon u v
    refine walk_eq_of_adj_eq g ?_ p
    intro x y he
    rcases hs he with H|H <;> cases b <;>
      first
      | have E := congrArg Prod.fst H
        norm_num [dir,east,north,Prod.fst_sub,Prod.snd_sub] at E
        exact (sub_eq_zero.mp E).symm
      | have E := congrArg Prod.snd H
        norm_num [dir,east,north,Prod.fst_sub,Prod.snd_sub] at E
        exact (sub_eq_zero.mp E).symm
  have hf : Function.Injective f := by
    intro u v H
    apply fiberPair_snd_injective (treeLabel_injective C hBox)
    apply Subtype.ext
    have J := hG u v
    cases b
    · exact Prod.ext J H
    · exact Prod.ext H J
  have hl {u v : SelfFiber N C b} (h : A.Adj u v) : f v≤f u+1 := by
    rcases hs h with H|H <;> cases b
    all_goals
      change along _ v.val.2.val≤along _ u.val.2.val+1
      have E₁ := congrArg Prod.fst H
      have E₂ := congrArg Prod.snd H
      norm_num [dir,east,north,Prod.fst_sub,Prod.snd_sub] at E₁ E₂
      simp only [along, Bool.false_eq_true, ite_false, ite_true]
      omega
  obtain ⟨a,ha⟩ := finite_interval_of_connected_injective Hcon f hf (fun {_ _} h => hl h)
  obtain ⟨u,hu⟩ := ha ⟨0,by exact Fintype.card_pos_iff.mpr hn⟩
  use u.val.2.val
  intro j hj
  have hstart : f u=a := by simpa using hu
  have form (v : SelfFiber N C b) (t : ℕ) (H : f v=a+(t:ℤ)) :
      v.val.2.val=u.val.2.val+(t:ℤ) • dir b := by
    have G := hG v u
    apply Prod.ext <;> cases b <;>
      simp [f,g,along,across,dir,east,north] at H hstart G ⊢ <;> omega
  by_cases hlt : j<m
  · obtain ⟨v,hv⟩ := ha ⟨j,by change j<Fintype.card (SelfFiber N C b); rw [HC]; exact hlt⟩
    rw [←form v j hv]
    exact v.val.2.prop
  · have hjm : j=m := by omega
    obtain ⟨v,hv⟩ := ha ⟨j-1,by change j-1<Fintype.card (SelfFiber N C b); rw [HC]; omega⟩
    have E := lattice_fiber_displacement C hBig (dir_unit b) v
    have F := form v (j-1) hv
    have H : (j:ℤ)=((j-1:ℕ):ℤ)+1 := by omega
    rw [H,add_zsmul,one_zsmul,←add_assoc,←F]
    have L := sub_eq_iff_eq_add.mp E
    rw [add_comm] at L
    rw [←L]
    exact v.val.1.prop

#print axioms direction_run_of_saturation
end KiwiLean.AuditA4
