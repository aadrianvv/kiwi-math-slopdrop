module

public import KiwiLean.Wave9_6MatchingComponents
import Mathlib.Data.Finset.Max

/-! Two-colour dense preliminary results for the near-spanning branch. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset Relation
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every present edge in the region has one of the two colours. -/
def TwoColoursOn (G : ColourGraph V) (S : Finset V) (c d : Fin 3) : Prop :=
  ∀ x∈S, ∀ y∈S, G.colour x y≠none → G.adj c x y ∨ G.adj d x y

private def Saturated (G : ColourGraph V) (c : Fin 3) (S X : Finset V) : Prop :=
  X⊆S ∧ ∀ x∈X, ∀ y∈S, ReflTransGen (G.adj c) x y → y∈X

omit [DecidableEq V] [Fintype V] in
private theorem on_saturated (G : ColourGraph V) (S : Finset V) (C : ColourComponent V) :
    Saturated G C.c S (C.on G S) := by
  refine ⟨fun _ hx => (ColourComponent.mem_on.mp hx).1,fun x hx y hy hxy => ?_⟩
  exact ColourComponent.mem_on.mpr ⟨hy,
    (show ReflTransGen (G.adj C.c) C.root x from (ColourComponent.mem_on.mp hx).2).trans hxy⟩

omit [Fintype V] in
private theorem Saturated.union {G : ColourGraph V} {c : Fin 3} {S X Y : Finset V}
    (hx : Saturated G c S X) (hy : Saturated G c S Y) : Saturated G c S (X∪Y) := by
  refine ⟨union_subset hx.1 hy.1,fun x h y hs p => ?_⟩
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (hx.2 x h y hs p)
  · exact mem_union_right _ (hy.2 x h y hs p)

private theorem saturated_cut (G : ColourGraph V) (S : Finset V) (c : Fin 3) (a : ℕ)
    (hS : 3*a<S.card)
    (hnear : ∀ C : ColourComponent V, C.c=c → ¬ S.card≤(C.on G S).card+a) :
    ∃ X : Finset V, Saturated G c S X ∧ a<X.card ∧ a<(S\X).card := by
  classical
  by_cases hlarge : ∃ C : ColourComponent V, C.c=c ∧ a<(C.on G S).card
  · obtain ⟨C,hc,hs⟩ := hlarge
    have sat := on_saturated G S C
    refine ⟨C.on G S,hc ▸ sat,hs,?_⟩
    have h := card_sdiff_add_card_eq_card sat.1
    have hfar := hnear C hc
    omega
  · let P := (univ : Finset V).powerset.filter fun X => Saturated G c S X ∧ X.card≤a
    have hP : P.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp,by simp [Saturated]⟩⟩
    obtain ⟨X,hX,hmax⟩ := P.exists_max_image card hP
    obtain ⟨hsat,hXa⟩ := (mem_filter.mp hX).2
    have he := card_sdiff_add_card_eq_card hsat.1
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(S\X).card)
    let C : ColourComponent V := ⟨c,x⟩
    let Y := C.on G S
    have hY : Y.card≤a := by
      by_contra! h
      exact hlarge ⟨C,rfl,h⟩
    have hdis : Disjoint X Y := by
      refine disjoint_left.mpr fun y hyx hyy => (mem_sdiff.mp hx).2 ?_
      have hy : ReflTransGen (G.adj c) x y := (ColourComponent.mem_on.mp hyy).2
      exact hsat.2 y hyx x (mem_sdiff.mp hx).1 (reach_reverse hy)
    have hsat' := hsat.union (on_saturated G S C)
    have hYne : 0<Y.card := card_pos.mpr ⟨x,ColourComponent.mem_on.mpr
      ⟨(mem_sdiff.mp hx).1,C.root_mem⟩⟩
    have hunion := card_union_of_disjoint hdis
    have hXa' : a<(X∪Y).card := by
      by_contra! hle
      have hh := hmax (X∪Y) (mem_filter.mpr ⟨by simp,hsat',hle⟩)
      omega
    refine ⟨X∪Y,hsat',hXa',?_⟩
    have hh : (S\(X∪Y)).card+(X∪Y).card=S.card := card_sdiff_add_card_eq_card hsat'.1
    omega

/-- In a large two-coloured region, one monochromatic component misses
at most 2b+2 of its vertices. -/
theorem two_colour_near_spanning (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (S : Finset V) (hs : 6*b+6<S.card) (c d : Fin 3)
    (hcol : TwoColoursOn G S c d) :
    ∃ C : ColourComponent V, (C.c=c ∨ C.c=d) ∧ S.card≤(C.on G S).card+2*b+2 := by
  by_cases h : ∃ C : ColourComponent V, C.c=c ∧ S.card≤(C.on G S).card+(2*b+2)
  · obtain ⟨C,hc,hsize⟩ := h
    exact ⟨C,Or.inl hc,by omega⟩
  · obtain ⟨X,hX,hXL,hXR⟩ := saturated_cut G S c (2*b+2) (by omega)
      (fun C hc hs => h ⟨C,hc,hs⟩)
    obtain ⟨D,hD,hDall⟩ := dense_join_component G hb d X (S\X) hXL hXR
      (fun x hx y hy hp => by
        rcases hcol x (hX.1 hx) y (mem_sdiff.mp hy).1 hp with hc | hd
        · exact ((mem_sdiff.mp hy).2 (hX.2 x hx y (mem_sdiff.mp hy).1
            (ReflTransGen.single hc))).elim
        · exact hd)
    have hsubset : S⊆D.on G S := by
      intro x hx
      apply ColourComponent.mem_on.mpr
      refine ⟨hx,hDall x ?_⟩
      by_cases hmem : x∈X
      · exact mem_union_left _ hmem
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hmem⟩)
    exact ⟨D,Or.inr hD,by have := card_le_card hsubset; omega⟩


omit [Fintype V] in
private theorem ordered_bool_split (S : Finset V) (p : V → Bool) :
    ∃ A B : Finset V, A∪B=S ∧ Disjoint A B ∧ A.card≤B.card ∧
      (∀ x∈A, ∀ y∈A, p x=p y) ∧ (∀ x∈B, ∀ y∈B, p x=p y) := by
  let A := S.filter fun x => p x=false
  let B := S.filter fun x => ¬p x=false
  have he : A∪B=S := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    by_cases hp : p x=false <;> simp [hp]
  have hdis : Disjoint A B := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have ha : ∀ x∈A, ∀ y∈A, p x=p y := fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hb : ∀ x∈B, ∀ y∈B, p x=p y := by
    intro x hx y hy
    exact (Bool.eq_true_of_ne_false (mem_filter.mp hx).2).trans
      (Bool.eq_true_of_ne_false (mem_filter.mp hy).2).symm
  by_cases h : A.card≤B.card
  · exact ⟨A,B,he,hdis,h,ha,hb⟩
  · exact ⟨B,A,(union_comm _ _).trans he,hdis.symm,Nat.le_of_lt (Nat.lt_of_not_ge h),hb,ha⟩

theorem same_side_present (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (S : Finset V) (hs : 4*b+4<S.card) (p : V→Bool) :
    ∃ x∈S, ∃ y∈S, G.colour x y≠none ∧ p x=p y := by
  obtain ⟨A,B,hAB,hdis,hcard,-,hp⟩ := ordered_bool_split S p
  have hcb : A.card+B.card=S.card := (card_union_of_disjoint hdis).symm.trans (congrArg card hAB)
  have hB : 2*b+2<B.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<B.card)
  obtain ⟨y,hy,hxy,-⟩ := exists_common_present G hb x x B hB
  exact ⟨x,hAB ▸ mem_union_right _ hx,y,hAB ▸ mem_union_right _ hy,hxy,hp x hx y hy⟩

omit [DecidableEq V] [Fintype V] in
private theorem other_colour (G : ColourGraph V) {S : Finset V} {c d f : Fin 3}
    (hc : c≠d) (hf : f=c ∨ f=d) (hcol : TwoColoursOn G S c d) :
    ∃ e : Fin 3, f≠e ∧ (e=c ∨ e=d) ∧ TwoColoursOn G S f e := by
  rcases hf with rfl | rfl
  · exact ⟨d,hc,Or.inr rfl,hcol⟩
  · exact ⟨c,hc.symm,Or.inl rfl,fun x hx y hy hp => (hcol x hx y hy hp).symm⟩

private theorem pure_match_component (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (c : Fin 3) (S : Finset V) (hs : 2*b+2<S.card)
    (hcol : ∀ x∈S, ∀ y∈S, G.colour x y≠none → G.adj c x y) :
    ∃ (C : ColourComponent V) (M : Finset (V×V)), C.c=c ∧
      (∀ x∈S, x∈C.carrier G) ∧ ¬Bipartite (C.rel G) ∧ IsMatching (C.rel G) M ∧
      used M⊆S ∧ S.card≤2*M.card+b+1 := by
  obtain ⟨C,hc,hall,hn⟩ := dense_clique_component G hb c S hs hcol
  obtain ⟨M,hM,hsub,hsize⟩ := dense_clique_matching G hb (C.rel G) S
    (fun x hx y hy _ hp => ⟨hall x hx,hc.symm ▸ hcol x hx y hy hp⟩)
  exact ⟨C,M,hc,hall,hn,hM,hsub,hsize⟩

/-- The two-colour region contains a connected matching of approximately one
quarter its vertices and a monochromatic edge within one of the two prescribed sides. -/
theorem two_colour_parity_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (S : Finset V) (hs : 12*b+12<S.card) (c d : Fin 3) (hc : c≠d)
    (hcol : TwoColoursOn G S c d) (p : V→Bool) :
    ∃ (D : ColourComponent V) (M : Finset (V×V)), (D.c=c ∨ D.c=d) ∧
      IsMatching (D.rel G) M ∧ used M⊆S ∧ S.card≤4*M.card+4*b+4 ∧
      ∃ x∈S, ∃ y∈S, D.rel G x y ∧ p x=p y := by
  obtain ⟨C,hcc,hCt⟩ := two_colour_near_spanning G hb S (by omega) c d hcol
  obtain ⟨e,-,he,hce⟩ := other_colour G hc hcc hcol
  let T := C.on G S
  change S.card≤T.card+2*b+2 at hCt
  have hT : T⊆S := fun _ hx => (ColourComponent.mem_on.mp hx).1
  have hC (x : V) (hx : x∈T) : x∈C.carrier G := (ColourComponent.mem_on.mp hx).2
  have hTall : 8*b+8<T.card := by omega
  have pure_branch (Z : Finset V) (hZ : Z⊆S) (hZc : T.card≤2*Z.card)
      (hP : ∀ x∈Z, ∀ y∈Z, G.colour x y≠none → G.adj e x y) :
      ∃ (D : ColourComponent V) (M : Finset (V×V)), (D.c=c ∨ D.c=d) ∧
        IsMatching (D.rel G) M ∧ used M⊆S ∧ S.card≤4*M.card+4*b+4 ∧
        ∃ x∈S, ∃ y∈S, D.rel G x y ∧ p x=p y := by
    have hpZ : 4*b+4<Z.card := by omega
    obtain ⟨D,M,hd,hZall,-,hM,hused,hMc⟩ := pure_match_component G hb e Z (by omega) hP
    obtain ⟨x,hx,y,hy,hxy,hpy⟩ := same_side_present G hb Z hpZ p
    exact ⟨D,M,hd ▸ he,hM,hused.trans hZ,by omega,
      x,hZ hx,y,hZ hy,⟨hZall x hx,hd.symm ▸ hP x hx y hy hxy⟩,hpy⟩
  by_cases hpar : ∃ x∈T, ∃ y∈T, C.rel G x y ∧ p x=p y
  · obtain ⟨M,hM⟩ := exists_maximum_on (C.rel G) T
    by_cases hm : T.card≤4*M.card
    · obtain ⟨x,hx,y,hy,hxy,hpy⟩ := hpar
      exact ⟨C,M,hcc,hM.1,hM.2.1.trans hT,by omega,x,hT hx,y,hT hy,hxy,hpy⟩
    · let Z := T\used M
      have hZc : Z.card+2*M.card=T.card := by
        rw [←hM.1.card_used]
        exact card_sdiff_add_card_eq_card hM.2.1
      apply pure_branch Z (sdiff_subset.trans hT) (by omega)
      intro x hx y hy hp
      rcases hce x (hT (mem_sdiff.mp hx).1) y (hT (mem_sdiff.mp hy).1) hp with hxy | hxy
      · exact (hM.unmatched_independent hx hy (G.adj_ne hxy)
          ⟨hC x (mem_sdiff.mp hx).1,hxy⟩).elim
      · exact hxy
  · obtain ⟨A,B,hAB,hdis,hle,-,hpb⟩ := ordered_bool_split T p
    have hB : B⊆T := fun _ hx => hAB ▸ mem_union_right _ hx
    have hTsz : T.card≤2*B.card := by
      have h := congrArg card hAB
      rw [card_union_of_disjoint hdis] at h
      omega
    apply pure_branch B (hB.trans hT) hTsz
    intro x hx y hy hp
    rcases hce x (hT (hB hx)) y (hT (hB hy)) hp with hxy | hxy
    · exact (hpar ⟨x,hB hx,y,hB hy,⟨hC x (hB hx),hxy⟩,hpb x hx y hy⟩).elim
    · exact hxy

#print axioms two_colour_parity_matching


omit [Fintype V] in
theorem IsMatching.union_components {G : ColourGraph V} {C D : ColourComponent V}
    {M N : Finset (V×V)} (hM : IsMatching (C.rel G) M) (hN : IsMatching (D.rel G) N)
    (hd : Disjoint (used M) (used N)) :
    IsMatching (componentUnion G C D) (M∪N) ∧ (M∪N).card=M.card+N.card :=
  (hM.mono (fun _ _ h => Or.inl h)).union (hN.mono (fun _ _ h => Or.inr h)) hd

/-- A large region using only two colours has an eligible pair covering all
but O(b) vertices by ordinary matching edges. -/
theorem two_colour_eligible_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (S : Finset V) (hs : 6*b+6<S.card) (c d : Fin 3) (hc : c≠d)
    (hcol : TwoColoursOn G S c d) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤2*M.card+6*b+6 := by
  obtain ⟨C,hcc,hCt⟩ := two_colour_near_spanning G hb S hs c d hcol
  obtain ⟨e,hce,-,hcE⟩ := other_colour G hc hcc hcol
  let T := C.on G S
  change S.card≤T.card+2*b+2 at hCt
  have hT : T⊆S := fun _ hx => (ColourComponent.mem_on.mp hx).1
  have hC (x : V) (hx : x∈T) : x∈C.carrier G := (ColourComponent.mem_on.mp hx).2
  by_cases hCb : Bipartite (C.rel G)
  · obtain ⟨p,hp⟩ := hCb
    obtain ⟨A,B,hAB,hdis,hcard,hpA,hpB⟩ := ordered_bool_split T p
    have hAc : A⊆T := fun _ hx => hAB ▸ mem_union_left _ hx
    have hBc : B⊆T := fun _ hx => hAB ▸ mem_union_right _ hx
    have hsum : A.card+B.card=T.card := (card_union_of_disjoint hdis).symm.trans (congrArg card hAB)
    have hpure (X : Finset V) (hX : X⊆T) (hpX : ∀ x∈X, ∀ y∈X, p x=p y) :
        ∀ x∈X, ∀ y∈X, G.colour x y≠none → G.adj e x y := by
      intro x hx y hy hva
      rcases hcE x (hT (hX hx)) y (hT (hX hy)) hva with hxy | hxy
      · exact (hp ⟨hC x (hX hx),hxy⟩ (hpX x hx y hy)).elim
      · exact hxy
    have hbB : 2*b+2<B.card := by omega
    obtain ⟨DB,MB,hDB,hBall,hDBn,hMB,husedB,hMBc⟩ :=
      pure_match_component G hb e B hbB (hpure B hBc hpB)
    by_cases hsmall : A.card≤2*b+2
    · exact ⟨DB,DB,MB,eligible_single hDBn,hMB.mono (fun _ _ h => Or.inl h),
        husedB.trans (hBc.trans hT),by omega⟩
    · obtain ⟨DA,MA,hDA,hAall,_,hMA,husedA,hMAc⟩ :=
        pure_match_component G hb e A (by omega) (hpure A hAc hpA)
      by_cases hx : (DA.carrier G ∩ DB.carrier G).Nonempty
      · obtain ⟨x,hxA,hxB⟩ := hx
        have hcol' : DA.c=DB.c := hDA.trans hDB.symm
        have heq := ColourComponent.same_carrier hcol' hxA hxB
        have hMAB : IsMatching (DB.rel G) MA := hMA.mono fun x _ h =>
          ⟨heq ▸ h.1,hcol' ▸ h.2⟩
        obtain ⟨hM,hMc⟩ := hMAB.union hMB (hdis.mono husedA husedB)
        refine ⟨DB,DB,MA∪MB,eligible_single hDBn,hM.mono (fun _ _ h => Or.inl h),?_,?_⟩
        · rw [used_union]
          exact union_subset (husedA.trans (hAc.trans hT)) (husedB.trans (hBc.trans hT))
        · omega
      · have hcross : ∀ x∈A, ∀ y∈B, G.colour x y≠none → C.rel G x y := by
          intro x hxA y hyB hv
          rcases hcE x (hT (hAc hxA)) y (hT (hBc hyB)) hv with hxy | hxy
          · exact ⟨hC x (hAc hxA),hxy⟩
          · have hya := DA.mem_of_adj (hAall x hxA) (hDA.symm ▸ hxy)
            exact (hx ⟨y,hya,hBall y hyB⟩).elim
        obtain ⟨J,hJ,hJj,hJsub,hJc⟩ := dense_join_matching G hb (C.rel G) A B hdis hcross
        let R := B\used J
        obtain ⟨N,hN,hNR,hNc⟩ := dense_clique_matching G hb (DB.rel G) R
          (fun x hx y hy _ hxy => ⟨hBall x (mem_sdiff.mp hx).1,
            hDB.symm ▸ hpure B hBc hpB x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy⟩)
        have hdis' : Disjoint (used J) (used N) := by
          exact disjoint_left.mpr fun _ hj hn => (mem_sdiff.mp (hNR hn)).2 hj
        obtain ⟨hM,hMc⟩ := hJ.union_components hN hdis'
        obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<B.card)
        have hel : EligiblePair G C DB :=
          eligible_of_nonbipartite_right (Or.inl (hDB.symm ▸ hce))
            ⟨y,hC y (hBc hy),hBall y hy⟩ hDBn
        have hR : R.card+J.card=B.card := by
          have hj := (hJ.card_used_inter_join hdis hJj).2
          have hl : J.card≤B.card := hj ▸ card_le_card inter_subset_right
          dsimp only [R]
          rw [card_sdiff,hj]
          omega
        rw [min_eq_left hcard] at hJc
        refine ⟨C,DB,J∪N,hel,hM,?_,by omega⟩
        rw [used_union]
        exact union_subset (hJsub.trans (hAB.symm ▸ hT))
          ((hNR.trans sdiff_subset).trans (hBc.trans hT))
  · obtain ⟨M,hM⟩ := exists_maximum_on (C.rel G) T
    let U := T\used M
    have hU : U.card+2*M.card=T.card := by
      rw [←hM.1.card_used]
      exact card_sdiff_add_card_eq_card hM.2.1
    by_cases hsmall : U.card≤2*b+2
    · exact ⟨C,C,M,eligible_single hCb,hM.1.mono (fun _ _ h => Or.inl h),
        hM.2.1.trans hT,by omega⟩
    · have hpure (x : V) (hx : x∈U) (y : V) (hy : y∈U) (hp : G.colour x y≠none) :
          G.adj e x y := by
        rcases hcE x (hT (mem_sdiff.mp hx).1) y (hT (mem_sdiff.mp hy).1) hp with hxy | hxy
        · exact (hM.unmatched_independent hx hy (G.adj_ne hxy)
            ⟨hC x (mem_sdiff.mp hx).1,hxy⟩).elim
        · exact hxy
      obtain ⟨D,N,hD,hDall,-,hN,husedN,hNc⟩ := pure_match_component G hb e U (by omega) hpure
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<U.card)
      have hel : EligiblePair G C D :=
        eligible_of_nonbipartite_left (Or.inl (hD.symm ▸ hce))
          ⟨x,hC x (mem_sdiff.mp hx).1,hDall x hx⟩ hCb
      have hdis : Disjoint (used M) (used N) := by
        exact disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp (husedN hn)).2 hm
      obtain ⟨hMN,hcard⟩ := hM.1.union_components hN hdis
      refine ⟨C,D,M∪N,hel,hMN,?_,by omega⟩
      rw [used_union]
      exact union_subset (hM.2.1.trans hT) ((husedN.trans sdiff_subset).trans hT)

#print axioms two_colour_eligible_matching

#print axioms two_colour_near_spanning
end
end KiwiLean.Wave9_6
