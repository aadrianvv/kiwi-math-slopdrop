module

public import KiwiLean.Wave9_6MatchingTwoColour

/-! The near-spanning-component branch of the reduced matching theorem. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem other_two_colours (c : Fin 3) :
    ∃ d e : Fin 3, c≠d ∧ c≠e ∧ d≠e ∧ ∀ k : Fin 3, k≠c → k=d ∨ k=e :=
  (by decide : ∀ c : Fin 3,
    ∃ d e : Fin 3, c≠d ∧ c≠e ∧ d≠e ∧ ∀ k : Fin 3, k≠c → k=d ∨ k=e) c

/-- A sufficiently large monochromatic component contains, together with
at most one intersecting second component, an eligible matching of one
third of its vertices up to an explicit error from missing neighbours. -/
theorem near_spanning_eligible_matching (G : ColourGraph V) {b : ℕ}
    (hb : G.HasMissingBound b) (C : ColourComponent V)
    (hs : 4*b+4<(C.on G univ).card) :
    ∃ (D E : ColourComponent V) (M : Finset (V×V)), EligiblePair G D E ∧
      IsMatching (componentUnion G D E) M ∧ used M⊆C.on G univ ∧
      (C.on G univ).card≤3*M.card+12*b+12 := by
  classical
  let T := C.on G univ
  change 4*b+4<T.card at hs
  have hC (x : V) (hx : x∈T) : x∈C.carrier G := (ColourComponent.mem_on.mp hx).2
  obtain ⟨M,hM⟩ := exists_maximum_on (C.rel G) T
  let U := T\used M
  have hU : U.card+2*M.card=T.card := by
    rw [←hM.1.card_used]
    exact card_sdiff_add_card_eq_card hM.2.1
  by_cases hsmall : U.card≤12*b+12
  · have hsize : T.card≤3*M.card+12*b+12 := by omega
    by_cases hCb : Bipartite (C.rel G)
    · obtain ⟨p,hp⟩ := hCb
      obtain ⟨x,hx,y,hy,hxy,hpxy⟩ := same_side_present G hb T hs p
      cases hc : G.colour x y with
      | none => exact (hxy hc).elim
      | some c =>
        let D : ColourComponent V := ⟨c,x⟩
        have hDx : D.rel G x y := ⟨D.root_mem,hc⟩
        have hne : C.c≠D.c := by
          intro he
          have hce : G.adj C.c x y := he.symm ▸ hDx.2
          exact hp ⟨hC x hx,hce⟩ hpxy
        exact ⟨C,D,M,eligible_of_parity_edge hne p hp (hC x hx) (hC y hy) hDx hpxy,
          hM.1.mono (fun _ _ h => Or.inl h),hM.2.1,hsize⟩
    · exact ⟨C,C,M,eligible_single hCb,hM.1.mono (fun _ _ h => Or.inl h),hM.2.1,hsize⟩
  · obtain ⟨d,e,hcd,hce,hde,hall⟩ := other_two_colours C.c
    have htwo : TwoColoursOn G U d e := by
      intro x hx y hy hp
      cases he : G.colour x y with
      | none => exact (hp he).elim
      | some k =>
        have ha : G.adj k x y := he
        have hn : k≠C.c := by
          intro h
          have hCxy : G.adj C.c x y := h ▸ ha
          exact hM.unmatched_independent hx hy (G.adj_ne hCxy) ⟨hC x (mem_sdiff.mp hx).1,hCxy⟩
        rcases hall k hn with rfl | rfl
        · exact Or.inl ha
        · exact Or.inr ha
    by_cases hm : 6*M.card≤T.card
    · obtain ⟨D,E,N,hel,hN,hused,hNc⟩ :=
        two_colour_eligible_matching G hb U (by omega) d e hde htwo
      exact ⟨D,E,N,hel,hN,hused.trans sdiff_subset,show T.card≤3*N.card+12*b+12 from by omega⟩
    · let p : V→Bool := if h : Bipartite (C.rel G) then h.choose else fun _ => false
      obtain ⟨D,N,hD,hN,hused,hNc,x,hx,y,hy,hDxy,hpxy⟩ :=
        two_colour_parity_matching G hb U (by omega) d e hde htwo p
      have hne : C.c≠D.c := by
        rcases hD with h | h
        · exact h.symm ▸ hcd
        · exact h.symm ▸ hce
      have hel : EligiblePair G C D := by
        by_cases hCb : Bipartite (C.rel G)
        · have hp : ∀ ⦃x y⦄, C.rel G x y → p x≠p y := by
            dsimp only [p]
            rw [dite_eq_left hCb]
            exact hCb.choose_spec
          exact eligible_of_parity_edge hne p hp (hC x (mem_sdiff.mp hx).1)
            (hC y (mem_sdiff.mp hy).1) hDxy hpxy
        · exact eligible_of_nonbipartite_left (Or.inl hne)
            ⟨x,hC x (mem_sdiff.mp hx).1,hDxy.1⟩ hCb
      have hdis : Disjoint (used M) (used N) :=
        disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp (hused hn)).2 hm
      obtain ⟨hMN,hcard⟩ := hM.1.union_components hN hdis
      refine ⟨C,D,M∪N,hel,hMN,?_,show T.card≤3*(M∪N).card+12*b+12 from by omega⟩
      rw [used_union]
      exact union_subset hM.2.1 (hused.trans sdiff_subset)

#print axioms near_spanning_eligible_matching
end
end KiwiLean.Wave9_6
