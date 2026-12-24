module

public import KiwiLean.SpeyerP2bcSupport.P2cTwoSeparationRank
public import KiwiLean.SpeyerP2bcSupport.FullLossExtension

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical Polynomial

variable {E : Type*} [Finite E]

omit [Finite E] in
theorem proper_two_sep_rank_loss_full (M : Matroid E) {A B : Set E}
    (h : ProperTwoSeparation M A B) : rankLoss M B A=1 := by
  obtain ⟨_,hE,_,_,hr⟩ := h
  unfold rankLoss
  rw [hE]
  omega

theorem marked_twoSep_rank (M : Matroid E) {A B : Set E}
    (h : ProperTwoSeparation M A B) (X : Set (Option A)) :
    zRank (fullLossMarkedMatroid M B A) X =
      zRank M (Subtype.val '' (Option.some ⁻¹' X)) +
        if none∈X then 1-rankLoss M B (Subtype.val '' (Option.some ⁻¹' X)) else 0 := by
  have ha : Subtype.val '' (Option.some ⁻¹' X) ⊆ A := by
    rintro e ⟨i,_,rfl⟩; exact i.property
  let t := rankLoss M B (Subtype.val '' (Option.some ⁻¹' X))
  have H : 0 ≤ t ∧ t≤1 := (proper_two_sep_rank_loss M h ha (Subset.rfl : B⊆B)).1
  rw [fullLossMarkedMatroid_rank]
  simp only [FullLoss,ha,proper_two_sep_rank_loss_full M h,true_and]
  change _+(if none∈X ∧ ¬t=1 then 1 else 0)=_+(if none∈X then 1-t else 0)
  by_cases hn : none∈X <;> by_cases he : t=1 <;> simp [hn,he]; omega

theorem marked_twoSep_factor_connected (M : Matroid E) (hM : RankIsConnected M)
    {A B : Set E} (h : ProperTwoSeparation M A B) :
    RankIsConnected (fullLossMarkedMatroid M B A) := by
  obtain ⟨hd,hE,hAs,hBs,hSum⟩ := (show ProperTwoSeparation M A B from h)
  let L := fullLossMarkedMatroid M B A
  have hL : L.E=univ := FiniteRankAxioms.matroid_ground _
  intro C D hsplit
  have hU : C∪D=univ := hsplit.2.2.2.1.trans hL
  have hnone : none∈C ∨ none∈D := by
    have H : none∈C∪D := by rw [hU]; trivial
    exact H
  have W {C D : Set (Option A)} (hsplit : RankSplit (zRank L) L.E C D)
      (h0 : none∉C) (h1 : none∈D) : False := by
    let X : Set E := Subtype.val '' (Option.some ⁻¹' C)
    let Y : Set E := Subtype.val '' (Option.some ⁻¹' D)
    have hXY : X∪Y=A := by
      have hh : C∪D=univ := hsplit.2.2.2.1.trans hL
      rw [←Set.image_union,←Set.preimage_union,hh,Set.preimage_univ]
      ext e
      simp
    have hXA : X⊆A := hXY ▸ subset_union_left
    have hYA : Y⊆A := hXY ▸ subset_union_right
    have hXn : X.Nonempty := by
      obtain ⟨e,he⟩ := hsplit.1
      cases e with
      | none => exact (h0 he).elim
      | some e => exact ⟨e,⟨e,he,rfl⟩⟩
    have hXB : Disjoint X B := hd.mono_left hXA
    have hXy : Disjoint X Y := by
      apply Set.disjoint_left.mpr
      rintro e ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
      have eq : b=a := Subtype.ext hb'
      exact (Set.disjoint_left.mp hsplit.2.2.1) ha (eq ▸ hb)
    have hsub := zRank_submod M X Y
    rw [Set.disjoint_iff_inter_eq_empty.mp hXy,hXY] at hsub
    have hzero : zRank M (∅:Set E)=0 := by simp [zRank]
    rw [hzero,zero_add] at hsub
    have rC : zRank L C=zRank M X := by
      rw [marked_twoSep_rank M h,ite_eq_right h0,add_zero]
    have rD : zRank L D=zRank M Y+1-rankLoss M B Y := by
      rw [marked_twoSep_rank M h,ite_eq_left h1]
      dsimp [Y]
      ring
    have rL : zRank L L.E=zRank M A := by
      rw [hL]
      exact markedExtension_rank_preserving M B A
    have hp := hsplit.2.2.2.2
    rw [rC,rD,rL] at hp
    have H := rankLoss_mono M B hYA
    rw [proper_two_sep_rank_loss_full M h] at H
    have hY1 : rankLoss M B Y=1 := by omega
    have hB : B.Nonempty := (Set.ncard_pos (s:=B)).mp (by omega)
    have hXe : X∪(Y∪B)=M.E := by rw [←union_assoc,hXY,hE]
    have hR : zRank M X + zRank M (Y∪B)=zRank M M.E := by
      unfold rankLoss at hY1 hp
      omega
    exact hM X (Y∪B) ⟨hXn, hB.mono subset_union_right, disjoint_union_right.mpr ⟨hXy,hXB⟩, hXe,hR⟩
  rcases hnone with h0 | h1
  · have hn : none∉D := fun hn=>(Set.disjoint_left.mp hsplit.2.2.1) h0 hn
    exact W (rankSplit_swap hsplit) hn h0
  · have hn : none∉C := fun hn=>(Set.disjoint_left.mp hsplit.2.2.1) hn h1
    exact W hsplit hn h1

#print axioms marked_twoSep_factor_connected
end KiwiLean.Speyer.Structure.Cells
