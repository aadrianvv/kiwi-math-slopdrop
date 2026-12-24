import KiwiLean.R398.OuterFaceDarts

/-! No primal edge of a graph connected after each vertex deletion
has both adjacent triangles in the same dual component. The
argument constructs a closed lattice walk carrying exactly unit
flux through that edge and then applies signed-ray conservation. -/

namespace KiwiLean.R404.Triangular

open Set Relation
open scoped Classical
noncomputable section

namespace DartLoop

theorem of_path_around_star {U : Set Site} {x y z : Site}
    (hxy : adjacent x y) (hxz : adjacent x z)
    (hx : x ∈ U) (path : Walk (U \ {x}) y z) :
    ∃ D : DartLoop, (∀ i, D.vertex i ∈ U) ∧
      ∀ v : Site, D.flux x v = mark (v=y) - mark (v=z) := by
  obtain ⟨n,u,uy,uz,step,mem⟩ := path.exists_path
  let v : Fin (n+2) → Site := Fin.cons x u
  let w : Fin (n+3) → Site := Fin.snoc v x
  have hw₀ : w 0 = x := by simp [w,v]
  have hwEnd : w (Fin.last (n+2)) = x := by simp [w]
  have wmid (j : Fin (n+1)) : w j.succ.castSucc = u j := by simp only [w,v,Fin.snoc_castSucc,Fin.cons_succ]
  have hw1 : w (0 : Fin (n+2)).succ = y := by
    rw [show (0 : Fin (n+2)).succ = (0 : Fin (n+1)).succ.castSucc from Fin.ext rfl,wmid,uy]
  have last : ∀ j : Fin (n+1), w j.castSucc.succ = u j := by
    intro j
    rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,wmid]
  have prev (j : Fin n) : w j.succ.castSucc.castSucc = u j.castSucc := by
    rw [show j.succ.castSucc.castSucc = j.castSucc.succ.castSucc from Fin.ext rfl,wmid]
  have he (i : Fin (n+2)) : adjacent (w i.castSucc) (w i.succ) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hp : w (Fin.last (n+1)).castSucc = z := by
        simpa [w,v,Fin.succ_last] using uz
      simpa only [Fin.succ_last,hwEnd,hp] using adjacent_symm hxz
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.castSucc_zero,hw₀,hw1] using hxy
      · have htt : w k.succ.castSucc.succ = u k.succ := last k.succ
        exact (prev k).symm ▸ htt.symm ▸ step k
  let D : DartLoop := ⟨n+2,w,hwEnd.trans hw₀.symm,he⟩
  have hmem (i : Fin (n+3)) : D.vertex i ∈ U := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change w (Fin.last (n+2)) ∈ U
      rw [hwEnd]
      exact hx
    · refine Fin.cases ?_ (fun k => ?_) j
      · change w (0 : Fin (n+2)).castSucc ∈ U
        rw [Fin.castSucc_zero,hw₀]
        exact hx
      · change w k.succ.castSucc ∈ U
        rw [wmid]
        exact (mem k).1
  refine ⟨D,hmem,?_⟩
  intro t
  unfold flux
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have hxz' : x ≠ z := adjacent_ne hxz
  have hxy' : x ≠ y := adjacent_ne hxy
  have lastV : D.vertex (Fin.last (n+1)).castSucc = z := by
    simpa [D,w,v,Fin.succ_last] using uz
  have hfirst : directedFlux x t (D.vertex (0 : Fin (n+1)).castSucc.castSucc)
      (D.vertex (0 : Fin (n+1)).castSucc.succ) = mark (t=y) := by
    change directedFlux x t (w (0 : Fin (n+1)).castSucc.castSucc)
      (w (0 : Fin (n+1)).castSucc.succ) = mark (t=y)
    rw [Fin.castSucc_zero,Fin.castSucc_zero,hw₀,hw1]
    simp [directedFlux,mark,hxy'.symm,eq_comm]
  have hlast : directedFlux x t (D.vertex (Fin.last (n+1)).castSucc)
      (D.vertex (Fin.last (n+1)).succ) = - mark (t=z) := by
    rw [lastV,Fin.succ_last]
    change directedFlux x t z (w (Fin.last (n+2))) = - mark (t=z)
    simp [hwEnd,directedFlux,mark,hxz'.symm,eq_comm]
  have hmid : ∑ i : Fin n, directedFlux x t (D.vertex i.succ.castSucc.castSucc)
      (D.vertex i.succ.castSucc.succ) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    change directedFlux x t (w i.succ.castSucc.castSucc) (w i.succ.castSucc.succ) = 0
    rw [prev i,last i.succ]
    have np : u i.castSucc ≠ x := (mem _).2
    have ns : u i.succ ≠ x := (mem _).2
    simp [directedFlux,mark,np,ns]
  rw [hfirst,hlast,hmid,add_zero,sub_eq_add_neg]

theorem exists_unit_flux {U : Set Site} (hU : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard)
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (hxy : adjacent x y) :
    ∃ D : DartLoop, (∀ i, D.vertex i ∈ U) ∧ D.flux x y = 1 := by
  have nxy : x ≠ y := adjacent_ne hxy
  have hw : ¬ U ⊆ ({x,y} : Set Site) := by
    intro hs
    have he : ({x,y} : Set Site).ncard = 2 := by simp [Set.ncard_insert_of_notMem,nxy]
    have f : ({x,y} : Set Site).Finite := by simp
    have hl := Set.ncard_le_ncard hs f
    omega
  obtain ⟨w,hwV,hwneq⟩ := Set.not_subset.mp hw
  have wx : w ≠ x := fun h => hwneq (by simp [h])
  have wy : w ≠ y := fun h => hwneq (by simp [h])
  obtain ⟨n,u,ux,uw,step,mem⟩ := (hU y x ⟨hx,nxy⟩ w ⟨hwV,wy⟩).exists_path
  have hn : n ≠ 0 := by rintro rfl; exact wx (uw.symm.trans ux)
  let z := u ((⟨0,Nat.zero_lt_of_ne_zero hn⟩ : Fin n).succ)
  have hz : z ∈ U \ {y} := mem _
  have hxz : adjacent x z := by
    have hh := step ⟨0,Nat.zero_lt_of_ne_zero hn⟩
    change adjacent (u (Fin.castSucc (⟨0,Nat.zero_lt_of_ne_zero hn⟩ : Fin n))) z at hh
    rwa [show Fin.castSucc (⟨0,Nat.zero_lt_of_ne_zero hn⟩ : Fin n) = 0 from Fin.ext rfl,ux] at hh
  obtain ⟨D,hD,hflux⟩ := of_path_around_star hxy hxz hx
    (hU x y ⟨hy,nxy.symm⟩ z ⟨hz.1,(adjacent_ne hxz).symm⟩)
  exact ⟨D,hD,by rw [hflux]; simp [mark,Ne.symm hz.2]⟩

end DartLoop

theorem PlaneCell.not_reachable_across_biconnected_edge {U : Set Site}
    (hU : ConnectedAfterDeletion U) (large : 3 ≤ U.ncard)
    {C D : PlaneCell} {a b : Site} (e : PlaneCell.EdgeBetween C D a b)
    (ha : a ∈ U) (hb : b ∈ U) : ¬ ReflTransGen (PlaneCell.passable U) C D := by
  have adj : adjacent a b := by
    cases e <;> simp [adjacent]; omega
  obtain ⟨L,lv,lflux⟩ := DartLoop.exists_unit_flux hU large ha hb adj
  intro h
  have he := PlaneCell.winding_eq_of_dual_walk h lv
  cases e with
  | diagonal a b => simp only [PlaneCell.winding] at he; linarith [L.winding_jump_diagonal a b]
  | vertical a b => simp only [PlaneCell.winding] at he; linarith [L.winding_jump_vertical a b]
  | horizontal a b => simp only [PlaneCell.winding] at he; linarith [L.winding_jump_horizontal a b]

end
end KiwiLean.R404.Triangular
