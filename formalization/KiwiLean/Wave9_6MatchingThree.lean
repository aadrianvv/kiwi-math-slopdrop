module

public import KiwiLean.Wave9_6MatchingPatterns
import KiwiLean.Wave9_6MatchingThreeFallback
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max

/-! Matchings in the three-main-component pattern. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : ColourGraph V} {S : Finset V} {σ : Equiv.Perm (Fin 3)}

private def firstOther (i : Fin 3) : Fin 3 := if i=0 then 1 else 0
private def secondOther (i : Fin 3) : Fin 3 := if i=2 then 1 else 2

private theorem remaining_colours (i : Fin 3) :
    firstOther i≠i ∧ secondOther i≠i ∧ firstOther i≠secondOther i ∧
      ∀ k : Fin 3, k≠i → k=firstOther i ∨ k=secondOther i :=
  (by decide : ∀ i : Fin 3,
    firstOther i≠i ∧ secondOther i≠i ∧ firstOther i≠secondOther i ∧
      ∀ k : Fin 3, k≠i → k=firstOther i ∨ k=secondOther i) i

omit [Fintype V] [DecidableEq V] in
private theorem cut_union (P : ThreeParts G S σ) (i : Fin 3) (x y : V) :
    P.cutRel i x y ↔ componentUnion G (P.main (firstOther i)) (P.main (secondOther i)) x y := by
  constructor
  · rintro ⟨k,hk,h⟩
    rcases (remaining_colours i).2.2.2 k hk with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨firstOther i,(remaining_colours i).1,h⟩
    · exact ⟨secondOther i,(remaining_colours i).2.1,h⟩

omit [Fintype V] [DecidableEq V] in
private theorem three_cut_symmetric (P : ThreeParts G S σ) {i : Fin 3} {x y : V}
    (h : P.cutRel i x y) : P.cutRel i y x := by
  obtain ⟨k,hk,ha,he⟩ := h
  exact ⟨k,hk,(P.main k).mem_of_adj ha he,G.adj_symm he⟩

omit [Fintype V] [DecidableEq V] in
private theorem cut_eligible (P : ThreeParts G S σ) (i : Fin 3) (hn : (P.part i).Nonempty)
    (h : ¬Bipartite (P.cutRel i)) :
    EligiblePair G (P.main (firstOther i)) (P.main (secondOther i)) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨h₁,h₂,h₃,-⟩ := remaining_colours i
  have hS := P.inside i hx
  have hcolour : (P.main (firstOther i)).c≠(P.main (secondOther i)).c := by
    rw [P.colour,P.colour]
    exact fun e => h₃ (σ.injective e)
  refine ⟨Or.inl hcolour,⟨x,(P.in_main _ x hS).mpr ?_,(P.in_main _ x hS).mpr ?_⟩,?_⟩
  · exact fun e => disjoint_left.mp (P.disjoint i _ (Ne.symm h₁)) hx e
  · exact fun e => disjoint_left.mp (P.disjoint i _ (Ne.symm h₂)) hx e
  · rintro ⟨p,hp⟩
    exact h ⟨p,fun x y hxy => hp ((cut_union P i x y).mp hxy)⟩

private def centre (P : ThreeParts G S σ) : Finset V := S\univ.biUnion P.part

omit [Fintype V] in
private theorem centre_main (P : ThreeParts G S σ) (i : Fin 3) {x : V} (hx : x∈centre P) :
    x∈(P.main i).carrier G :=
  (P.in_main i x (mem_sdiff.mp hx).1).mpr
    (fun h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))

omit [Fintype V] in
private theorem centre_cards (P : ThreeParts G S σ) :
    (centre P).card+(∑ i, (P.part i).card)=S.card := by
  have hu : univ.biUnion P.part⊆S := by
    intro x hx
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp hx
    exact P.inside i hi
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint P.part :=
    fun _ _ _ _ h => P.disjoint _ _ h
  rw [←card_biUnion hd]
  exact card_sdiff_add_card_eq_card hu

private theorem bipartite_cut_iff_centre_colour (P : ThreeParts G S σ) (i : Fin 3) {b : ℕ}
    (hb : G.HasMissingBound b) (hlarge : ∀ j : Fin 3, 2*b+2<(P.part j).card)
    (hBi : Bipartite (P.cutRel i)) :
    ∀ x∈centre P, ∀ y∈centre P, G.colour x y≠none → (P.main i).rel G x y := by
  have hi : 2*b+2<(P.part i).card := hlarge i
  have hj : 2*b+2<(S\P.part i).card := by
    let j := firstOther i
    have hsub : P.part j⊆S\P.part i := fun x hx =>
      mem_sdiff.mpr ⟨P.inside _ hx,fun hh =>
        disjoint_left.mp (P.disjoint j i (remaining_colours i).1) hx hh⟩
    exact (hlarge j).trans_le (card_le_card hsub)
  obtain ⟨-,h⟩ := P.bipartite_cut_constraints hb i hi hj hBi
  intro x hx y hy hp
  have notPrivate (z : V) (hz : z∈centre P) (j : Fin 3) : z∉P.part j :=
    fun h => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  exact h x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,notPrivate x hx i⟩)
    y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,notPrivate y hy i⟩)
    (fun j h => notPrivate x hx j h.1) hp

omit [Fintype V] in
/-- The sum of the internal matching credits in the three cuts counts
each central edge twice. -/
private theorem sum_centre_credits (P : ThreeParts G S σ) (M : Finset (V×V))
    (hM : IsMatching (fun x y => G.colour x y≠none) M) (hU : used M⊆centre P) :
    let credit (i : Fin 3) : ℕ := by
      classical
      exact (M.filter fun (x : V×V) => P.cutRel i x.1 x.2).card
    (∑ i, credit i)=2*M.card := by
  classical
  dsimp only
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have he (x : V×V) (hx : x∈M) :
      (∑ i : Fin 3, if P.cutRel i x.1 x.2 then 1 else 0) = (2:ℕ) := by
    have hne := (hM.1 x hx).1
    cases h : G.colour x.1 x.2 with
    | none => exact (hne h).elim
    | some c =>
      let k := σ.symm c
      have hcol : (P.main k).c=c := by rw [P.colour]; exact σ.apply_symm_apply c
      have hrel : (P.main k).rel G x.1 x.2 := ⟨centre_main P k (hU (left_mem_used hx)),hcol.symm ▸ h⟩
      have heq (i : Fin 3) : P.cutRel i x.1 x.2 ↔ k≠i := by
        constructor
        · rintro ⟨l,hl,hrel'⟩
          have hh : (P.main l).c=c := Option.some.inj (hrel'.2.symm.trans h)
          have hkl : k=l := σ.injective ((P.colour k).symm.trans (hcol.trans
            (hh.symm.trans (P.colour l))))
          exact hkl.symm ▸ hl
        · exact fun hk => ⟨k,hk,hrel⟩
      simp_rw [heq]
      exact (by decide : ∀ k : Fin 3, (∑ i : Fin 3, if k≠i then 1 else 0)=2) k
  rw [sum_const_nat he,Nat.mul_comm,←card_eq_sum_ones]

/-- The small-private-part case. The target may be rounded down by a uniform
linear error so that the centre is large even at boundary sizes. -/
theorem small_three_eligible_matching (P : ThreeParts G S σ) {b : ℕ}
    (hb : G.HasMissingBound b) (hlarge : ∀ i : Fin 3, 2*b+2<(P.part i).card)
    (t : ℕ) (ht : 3*t+6*b+6≤S.card) (hsmall : ∀ i : Fin 3, (P.part i).card<t) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ t≤M.card+b := by
  classical
  let Z := centre P
  let a (i : Fin 3) := (P.part i).card
  have hz : Z.card+(∑ i, a i)=S.card := centre_cards P
  have hsize : 2*b+2<Z.card := by
    have ha : (∑ i, a i)≤3*t := by
      simpa [sum_const] using sum_le_sum (s := (univ : Finset (Fin 3)))
        (fun i _ => Nat.le_of_lt (hsmall i))
    omega
  obtain ⟨M,hM,hU,hMc⟩ := dense_clique_matching G hb (fun x y => G.colour x y≠none) Z
    (fun _ _ _ _ _ h => h)
  let credit (i : Fin 3) := (M.filter fun (x : V×V) => P.cutRel i x.1 x.2).card
  have hcredit : (∑ i, credit i)=2*M.card := sum_centre_credits P M hM hU
  let d (i : Fin 3) := t-a i
  have hd : (∑ i, d i)+(∑ i, a i)=3*t := by
    rw [← sum_add_distrib]
    have hdd (i : Fin 3) : d i+a i=t := Nat.sub_add_cancel (le_of_lt (hsmall i))
    rw [sum_congr rfl (fun i _ => hdd i)]
    simp [sum_const,Nat.mul_comm]
  have hpos (i : Fin 3) : 0<d i := by have := hsmall i; dsimp only [d,a]; omega
  have hey : ∃ i : Fin 3, ¬Bipartite (P.cutRel i) ∧ d i≤credit i := by
    by_cases hp : ∃ i : Fin 3, Bipartite (P.cutRel i)
    · obtain ⟨i,hi⟩ := hp
      have hZ : ∀ x∈Z, ∀ y∈Z, G.colour x y≠none → (P.main i).rel G x y :=
        bipartite_cut_iff_centre_colour P i hb hlarge hi
      obtain ⟨C,hC,hall,hCnb⟩ := dense_clique_component G hb (P.main i).c Z hsize
        (fun x hx y hy hp => (hZ x hx y hy hp).2)
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<Z.card)
      have hCe := ColourComponent.same_carrier hC (hall z hz) (centre_main P i hz)
      have hnon : ¬Bipartite ((P.main i).rel G) := by
        rintro ⟨p,hp⟩
        exact hCnb ⟨p,fun x y h => hp ⟨hCe ▸ h.1,hC ▸ h.2⟩⟩
      have hoth (j : Fin 3) (hji : j≠i) : ¬Bipartite (P.cutRel j) ∧ credit j=M.card := by
        constructor
        · rintro ⟨p,hp⟩
          exact hnon ⟨p,fun x y h => hp ⟨i,hji.symm,h⟩⟩
        · have he : M.filter (fun x => P.cutRel j x.1 x.2) = M := by
            apply filter_true_of_mem
            intro e he
            exact ⟨i,hji.symm,hZ _ (hU (left_mem_used he)) _ (hU (right_mem_used he)) (hM.1 e he).1⟩
          exact congrArg card he
      let j := firstOther i
      let k := secondOther i
      obtain ⟨hj,hk,hjk,-⟩ := remaining_colours i
      have hdjk : d j+d k≤(∑ i : Fin 3, d i) := by
        have hsub : ({j,k} : Finset (Fin 3))⊆univ := subset_univ _
        have he := sum_le_sum_of_subset hsub (f := d)
        rw [sum_pair hjk] at he
        exact he
      have hdc : d j+d k≤2*M.card := by omega
      by_cases hfit : d j≤M.card
      · obtain ⟨hj',hcj⟩ := hoth j hj
        exact ⟨j,hj',hcj.symm ▸ hfit⟩
      · obtain ⟨hk',hck⟩ := hoth k hk
        exact ⟨k,hk',hck.symm ▸ (by omega : d k≤M.card)⟩
    · by_contra hnone
      have hlt (i : Fin 3) : credit i≤d i-1 := by
        have hnon : ¬Bipartite (P.cutRel i) := fun h => hp ⟨i,h⟩
        have hn : ¬d i≤credit i := fun h => hnone ⟨i,hnon,h⟩
        omega
      have hh : (∑ i : Fin 3, credit i)≤∑ i, d i :=
        sum_le_sum (fun i _ => (hlt i).trans (Nat.sub_le _ _))
      omega
  obtain ⟨i,hBi,hi⟩ := hey
  let A := S\P.part i
  let B := P.part i
  let N := M.filter fun x => P.cutRel i x.1 x.2
  have hN : IsMatching (P.cutRel i) N :=
    ⟨fun _ he => ⟨(mem_filter.mp he).2,(hM.1 _ (mem_filter.mp he).1).2⟩,
      (hM.subset (filter_subset _ _)).2⟩
  have hNsub : used N⊆A := ((used_mono (filter_subset _ _)).trans hU).trans
    (fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun hh =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,hh⟩)⟩)
  have hAB : A.card+B.card=S.card := card_sdiff_add_card_eq_card (P.inside i)
  have hB : B.card<t := hsmall i
  have htN : t≤N.card+B.card := by change t-a i≤N.card at hi; change t≤N.card+a i; omega
  have hdis : Disjoint A B := disjoint_left.mpr fun _ h hs => (mem_sdiff.mp h).2 hs
  obtain ⟨R,hR,huR,hRc⟩ := reserve_join_matching G hb (P.cutRel i) A B hdis
    (fun x hx y hy h => three_cut_symmetric P (P.cut_colour i hy hx (by rwa [G.symm])))
    N hN hNsub t (by omega) (by omega) htN
  refine ⟨P.main (firstOther i),P.main (secondOther i),R,cut_eligible P i
    (card_pos.mp (by have := hlarge i; omega)) hBi,
    hR.mono (fun x y h => (cut_union P i x y).mp h),?_,hRc⟩
  exact huR.trans (union_subset sdiff_subset (P.inside i))


omit [Fintype V] in
private theorem majority_matching {R Q : V→V→Prop} {M : Finset (V×V)}
    (hM : IsMatching (fun x y => R x y ∨ Q x y) M) :
    ∃ N : Finset (V×V), N⊆M ∧ M.card≤2*N.card ∧
      (IsMatching R N ∨ IsMatching Q N) := by
  classical
  let X := M.filter fun e => R e.1 e.2
  let Y := M.filter fun e => ¬R e.1 e.2
  have hsum : X.card+Y.card=M.card := card_filter_add_card_filter_not _
  have hX : IsMatching R X :=
    ⟨fun e he => ⟨(mem_filter.mp he).2,(hM.1 _ (mem_filter.mp he).1).2⟩,
      (hM.subset (filter_subset _ _)).2⟩
  have hY : IsMatching Q Y :=
    ⟨fun e he => ⟨((hM.1 _ (mem_filter.mp he).1).1).resolve_left (mem_filter.mp he).2,
      (hM.1 _ (mem_filter.mp he).1).2⟩,(hM.subset (filter_subset _ _)).2⟩
  by_cases h : X.card≤Y.card
  · exact ⟨Y,filter_subset _ _,by omega,Or.inr hY⟩
  · exact ⟨X,filter_subset _ _,by omega,Or.inl hX⟩

private theorem pure_private_clique {b : ℕ}
    (hb : G.HasMissingBound b) (i : Fin 3) (U : Finset V) (hU : 2*b+2<U.card)
    (hpure : ∀ x∈U, ∀ y∈U, G.colour x y≠none → G.adj (σ i) x y) :
    ∃ R : ColourComponent V, R.c=σ i ∧ (∀ x∈U, x∈R.carrier G) ∧ ¬Bipartite (R.rel G) := by
  exact dense_clique_component G hb (σ i) U hU hpure

/-- Large private part whose two main neighbouring components form an
eligible union. -/
theorem large_three_eligible_cut (P : ThreeParts G S σ) {b : ℕ} (hb : G.HasMissingBound b)
    (hlarge : ∀ j : Fin 3, 2*b+2<(P.part j).card)
    (i : Fin 3) (t : ℕ) (ht : 3*t+6*b+6≤S.card) (ha : t≤(P.part i).card)
    (hnb : ¬Bipartite (P.cutRel i)) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ t≤M.card+b := by
  classical
  let A := P.part i
  let B := S\A
  have hAB : A.card+B.card=S.card := by
    have h : B.card+A.card=S.card := card_sdiff_add_card_eq_card (P.inside i)
    omega
  have hAd : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  obtain ⟨M,hM⟩ := exists_maximum_on (P.cutRel i) A
  by_cases hd : t≤M.card+B.card
  · obtain ⟨N,hN,hNsub,hNc⟩ := reserve_join_matching G hb (P.cutRel i) A B hAd
      (fun _ hx _ hy hp => P.cut_colour i hx hy hp)
      M hM.1 hM.2.1 t ha (by omega) hd
    have he := cut_eligible P i (card_pos.mp (by have := hlarge i; omega)) hnb
    exact ⟨_,_,N,he,hN.mono (fun x y h => (cut_union P i x y).mp h),
      hNsub.trans (union_subset (P.inside i) sdiff_subset),hNc⟩
  · let U := A\used M
    have hU : U.card+2*M.card=A.card := by
      rw [←hM.1.card_used]
      exact card_sdiff_add_card_eq_card hM.2.1
    have hUb : 2*b+2<U.card := by omega
    have hpure (x : V) (hx : x∈U) (y : V) (hy : y∈U) (hv : G.colour x y≠none) :
        G.adj (σ i) x y := by
      cases he : G.colour x y with
      | none => exact (hv he).elim
      | some c =>
        let k := σ.symm c
        have hck : (P.main k).c=c := (P.colour k).trans (σ.apply_symm_apply c)
        have hxy : G.adj (P.main k).c x y := hck.symm ▸ he
        by_cases hk : k=i
        · have hh : σ i=c := (P.colour i).symm.trans (hk ▸ hck)
          exact hh.symm ▸ he
        · have haX : x∈A := (mem_sdiff.mp hx).1
          have hnm : x∉P.part k := fun h => disjoint_left.mp (P.disjoint i k (Ne.symm hk)) haX h
          have hrel : P.cutRel i x y :=
            ⟨k,hk,(P.in_main k x (P.inside i haX)).mpr hnm,hxy⟩
          exact (hM.unmatched_independent hx hy (G.adj_ne hxy) hrel).elim
    obtain ⟨R,hR,hRall,hRnb⟩ := pure_private_clique hb i U hUb hpure
    obtain ⟨N,hN,hNsub,hNc⟩ := dense_clique_matching G hb (R.rel G) U
      (fun x hx y hy _ hxy => ⟨hRall x hx,hR.symm ▸ hpure x hx y hy hxy⟩)
    obtain ⟨M',hsubM,hcM,hcase⟩ := majority_matching
      (hM.1.mono (fun x y h => (cut_union P i x y).mp h))
    have hdis : Disjoint (used N) (used M') := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact (mem_sdiff.mp (hNsub hx)).2 (used_mono hsubM hy)
    have combine (j : Fin 3) (hji : j≠i) (hMatch : IsMatching ((P.main j).rel G) M') :
        ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
          IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ t≤M.card+b := by
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<U.card)
      have hA : x∈A := (mem_sdiff.mp hx).1
      have hPj : x∉P.part j := fun h => disjoint_left.mp (P.disjoint i j (Ne.symm hji)) hA h
      have hcol : R.c≠(P.main j).c := by rw [hR,P.colour]; exact fun h => hji (σ.injective h.symm)
      have hel : EligiblePair G R (P.main j) := eligible_of_nonbipartite_left (Or.inl hcol)
        ⟨x,hRall x hx,(P.in_main j x (P.inside i hA)).mpr hPj⟩ hRnb
      obtain ⟨hNM,hNMc⟩ := hN.union_components hMatch hdis
      refine ⟨R,P.main j,N∪M',hel,hNM,?_,by omega⟩
      rw [used_union]
      exact union_subset ((hNsub.trans sdiff_subset).trans (P.inside i))
        (((used_mono hsubM).trans hM.2.1).trans (P.inside i))
    rcases hcase with h1 | h2
    · exact combine _ (remaining_colours i).1 h1
    · exact combine _ (remaining_colours i).2.1 h2

#print axioms large_three_eligible_cut


private theorem max_cut_colour_matching (P : ThreeParts G S σ) {b : ℕ}
    (hb : G.HasMissingBound b) (i : Fin 3) :
    ∃ (j : Fin 3) (M : Finset (V×V)), j≠i ∧ IsMatching ((P.main j).rel G) M ∧
      (∀ e∈M, e.1∈P.part i ∧ e.2∈S\P.part i) ∧
      min (P.part i).card (S\P.part i).card≤2*M.card+b ∧
      ∀ k : Fin 3, k≠i → ∀ N : Finset (V×V), IsMatching ((P.main k).rel G) N →
        (∀ e∈N, e.1∈P.part i ∧ e.2∈S\P.part i) → N.card≤M.card := by
  classical
  let Good (a : Fin 3 × Finset (V×V)) := a.1≠i ∧ IsMatching ((P.main a.1).rel G) a.2 ∧
    ∀ e∈a.2, e.1∈P.part i ∧ e.2∈S\P.part i
  let Cand := univ.filter Good
  have hcan : Cand.Nonempty := by
    refine ⟨(firstOther i,∅),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ⟨(remaining_colours i).1,by simp [IsMatching],by simp⟩
  obtain ⟨⟨j,M⟩,hM,hmax⟩ := Cand.exists_max_image (fun a => a.2.card) hcan
  obtain ⟨hji,hm,hcross⟩ := (mem_filter.mp hM).2
  have hDom (k : Fin 3) (hki : k≠i) (N : Finset (V×V))
      (hN : IsMatching ((P.main k).rel G) N)
      (hc : ∀ e∈N, e.1∈P.part i ∧ e.2∈S\P.part i) : N.card≤M.card :=
    hmax (k,N) (mem_filter.mpr ⟨mem_univ _,hki,hN,hc⟩)
  refine ⟨j,M,hji,hm,hcross,?_,hDom⟩
  have hdis : Disjoint (P.part i) (S\P.part i) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  obtain ⟨J,hJ,hJcross,_,hJc⟩ := dense_join_matching G hb (P.cutRel i) (P.part i) (S\P.part i)
    hdis (fun _ hx _ hy hp => P.cut_colour i hx hy hp)
  obtain ⟨K,hKJ,hKc,hK⟩ := majority_matching (hJ.mono (fun x y h => (cut_union P i x y).mp h))
  have hKcross (e : V×V) (he : e∈K) := hJcross e (hKJ he)
  rcases hK with hKa | hKb
  · have h := hDom _ (remaining_colours i).1 K hKa hKcross
    omega
  · have h := hDom _ (remaining_colours i).2.1 K hKb hKcross
    omega

private theorem other_part_join (P : ThreeParts G S σ) {b : ℕ}
    (hb : G.HasMissingBound b) {i k : Fin 3} (hki : k≠i)
    (hlarge : (P.part k).card≤(P.part i).card) :
    ∃ (j : Fin 3) (M : Finset (V×V)), j≠i ∧ IsMatching ((P.main j).rel G) M ∧
      (∀ e∈M, e.1∈P.part i ∧ e.2∈S\P.part i) ∧ (P.part k).card≤M.card+b := by
  have hchoose : ∃ j : Fin 3, j≠i ∧ j≠k ∧ ∀ l : Fin 3, l≠i → l≠k → l=j :=
    (by decide : ∀ i k : Fin 3, k≠i → ∃ j : Fin 3,
      j≠i ∧ j≠k ∧ ∀ l : Fin 3, l≠i → l≠k → l=j) i k hki
  obtain ⟨j,hji,hjk,hd⟩ := hchoose
  have hdis := P.disjoint i k hki.symm
  have hBsub : P.part k⊆S\P.part i :=
    fun _ hx => mem_sdiff.mpr ⟨P.inside _ hx,fun h => disjoint_left.mp hdis h hx⟩
  have hjoin (x : V) (hx : x∈P.part i) (y : V) (hy : y∈P.part k) (hp : G.colour x y≠none) :
      (P.main j).rel G x y := by
    obtain ⟨l,hli,hl⟩ := P.cut_colour i hx (hBsub hy) hp
    have hlk : l≠k := by
      intro h
      subst l
      exact (P.in_main k y (P.inside k hy)).mp ((P.main k).mem_of_adj hl.1 hl.2) hy
    exact hd l hli hlk ▸ hl
  obtain ⟨M,hm,hcross,_,hcard⟩ := dense_join_matching G hb ((P.main j).rel G) _ _ hdis hjoin
  rw [min_eq_right hlarge] at hcard
  exact ⟨j,M,hji,hm,fun e he => ⟨(hcross e he).1,hBsub (hcross e he).2⟩,hcard⟩

/-- Either the large private part of a bipartite cut yields the matching
directly, or it supplies the quantitative premises for the exterior case. -/
theorem large_three_bipartite_or_late (P : ThreeParts G S σ) {b : ℕ}
    (hb : G.HasMissingBound b) (hlarge : ∀ k : Fin 3, 2*b+2<(P.part k).card)
    (i : Fin 3) (t : ℕ) (_ha : t≤(P.part i).card)
    (hlargest : ∀ k, (P.part k).card≤(P.part i).card) (hBi : Bipartite (P.cutRel i)) :
    (∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ t≤M.card+6*b+6) ∨
    (∃ (j : Fin 3) (M : Finset (V×V)), j≠i ∧ IsMatching ((P.main j).rel G) M ∧
      (∀ e∈M, e.1∈P.part i ∧ e.2∈S\P.part i) ∧
      min (P.part i).card (S\P.part i).card≤2*M.card+b ∧
      M.card+3*b+3<2*t-(P.part i).card ∧
      ∀ k, k≠i → (P.part k).card≤M.card+b) := by
  classical
  let A := P.part i
  let B := S\A
  obtain ⟨j,M,hji,hM,hcross,hMc,hdom⟩ := max_cut_colour_matching P hb i
  have hB : 2*b+2<B.card := by
    let k := firstOther i
    have hk : k≠i := (remaining_colours i).1
    have hs : P.part k⊆B :=
      fun _ h => mem_sdiff.mpr ⟨P.inside _ h,fun h' => disjoint_left.mp (P.disjoint k i hk) h h'⟩
    exact (hlarge k).trans_le (card_le_card hs)
  obtain ⟨hpure,-⟩ := P.bipartite_cut_constraints hb i (hlarge i) hB hBi
  obtain ⟨R,hR,hRall,hRnb⟩ := pure_private_clique hb i A (hlarge i) hpure
  let d := 2*t-A.card
  by_cases hshort : M.card+3*b+3<d
  · refine Or.inr ⟨j,M,hji,hM,hcross,hMc,hshort,?_⟩
    intro k hk
    obtain ⟨l,N,hli,hN,hNcross,hNc⟩ := other_part_join P hb hk (hlargest k)
    exact hNc.trans (Nat.add_le_add_right (hdom l hli N hN hNcross) b)
  · apply Or.inl
    let r := min M.card d
    obtain ⟨J,hJM,hJc⟩ := exists_subset_card_eq (min_le_left M.card d)
    change J.card=r at hJc
    have hJ : IsMatching ((P.main j).rel G) J := hM.subset hJM
    have hJcross (e : V×V) (he : e∈J) : e.1∈A ∧ e.2∈B := hcross e (hJM he)
    have hd : Disjoint A B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have hcr := (hJ.card_used_inter_join hd hJcross).1
    have hr : (A\used J).card+r=A.card := by
      rw [card_sdiff,hcr,hJc]
      have he : r≤A.card := by
        rw [←hJc,←hcr]
        exact card_le_card inter_subset_right
      omega
    obtain ⟨K,hK,hKsub,hKc⟩ := dense_clique_matching G hb (R.rel G) (A\used J)
      (fun x hx y hy _ hxy => ⟨hRall x (mem_sdiff.mp hx).1,hR.symm ▸
        hpure x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy⟩)
    have hdis : Disjoint (used K) (used J) := by
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hKsub hx)).2 hy
    obtain ⟨hN,hNc⟩ := hK.union_components hJ hdis
    obtain ⟨x,hx⟩ := card_pos.mp ((show 0<2*b+2 by omega).trans (hlarge i))
    have hxMain : x∈(P.main j).carrier G := (P.in_main j x (P.inside i hx)).mpr
      (fun hc => disjoint_left.mp (P.disjoint i j (Ne.symm hji)) hx hc)
    have hcol : R.c≠(P.main j).c := by rw [hR,P.colour]; exact fun h => hji (σ.injective h.symm)
    have hel : EligiblePair G R (P.main j) :=
      eligible_of_nonbipartite_left (Or.inl hcol) ⟨x,hRall x hx,hxMain⟩ hRnb
    have hbound : 2*t≤A.card+r+3*b+3 := by
      dsimp only [r,d] at hshort ⊢
      omega
    refine ⟨R,P.main j,K∪J,hel,hN,?_,by omega⟩
    rw [used_union]
    refine union_subset (hKsub.trans (sdiff_subset.trans (P.inside i))) ?_
    intro z hz
    obtain ⟨e,he,hm⟩ := mem_biUnion.mp hz
    rcases (show z=e.1 ∨ z=e.2 from by simpa [ends] using hm) with rfl | rfl
    · exact P.inside i (hJcross e he).1
    · exact (mem_sdiff.mp (hJcross e he).2).1

#print axioms large_three_bipartite_or_late


/-- The three-main-component matching bound, with room for all integer
rounding and missing-neighbour losses. -/
theorem three_eligible_matching (P : ThreeParts G S σ) {b : ℕ} (hb : G.HasMissingBound b)
    (hlarge : ∀ i : Fin 3, 2*b+2<(P.part i).card) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤3*M.card+40*b+40 := by
  let t := (S.card-6*b-6)/3
  have hs : 6*b+6≤S.card := by
    have hsum := centre_cards P
    have hparts : (∑ i : Fin 3, (2*b+2))≤∑ i, (P.part i).card :=
      sum_le_sum fun i _ => (hlarge i).le
    simp [sum_const] at hparts
    omega
  have ht : 3*t+6*b+6≤S.card := by dsimp only [t]; omega
  have hr : S.card≤3*t+6*b+8 := by dsimp only [t]; omega
  have lift_result (hh : ∃ (C D : ColourComponent V) (M : Finset (V×V)),
      EligiblePair G C D ∧ IsMatching (componentUnion G C D) M ∧ used M⊆S ∧
        t≤M.card+6*b+6) :
      ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
        IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤3*M.card+40*b+40 := by
    obtain ⟨C,D,M,hel,hm,hu,hc⟩ := hh
    exact ⟨C,D,M,hel,hm,hu,by omega⟩
  by_cases hsmall : ∀ i, (P.part i).card<t
  · obtain ⟨C,D,M,hel,hm,hu,hc⟩ := small_three_eligible_matching P hb hlarge t ht hsmall
    exact lift_result ⟨C,D,M,hel,hm,hu,by omega⟩
  · obtain ⟨i,hi,himax⟩ := (univ : Finset (Fin 3)).exists_max_image
      (fun k => (P.part k).card) ⟨0,mem_univ _⟩
    have ha : t≤(P.part i).card := by
      by_contra! h
      exact hsmall fun k => (himax k (mem_univ _)).trans_lt h
    by_cases hBi : Bipartite (P.cutRel i)
    · rcases large_three_bipartite_or_late P hb hlarge i t ha
        (fun k => himax k (mem_univ _)) hBi with h | h
      · exact lift_result h
      · obtain ⟨j,M,hji,hM,hcross,hdegree,hshort,hother⟩ := h
        exact lift_result (late_three_fallback P hb hlarge i t ht ha hBi j hji M hM hcross
          hdegree hshort hother)
    · obtain ⟨C,D,M,hel,hm,hu,hc⟩ := large_three_eligible_cut P hb hlarge i t ht ha hBi
      exact lift_result ⟨C,D,M,hel,hm,hu,by omega⟩

#print axioms three_eligible_matching

#print axioms small_three_eligible_matching
end
end KiwiLean.Wave9_6
