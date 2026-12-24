module

public import KiwiLean.SpeyerP2bcSupport.P2bAppendableBoolean
public import KiwiLean.SpeyerP2bcSupport.P2bTightTerminalSum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open KiwiLean.Speyer.Structure.Cells (tightOccupation)
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem rankDeficit_contract_decompose (M : Matroid E) {L X : Set E}
    (hLX : L⊆X) (hX : X⊆M.E) :
    rankDeficit M X=rankDeficit M L+rankDeficit (M ／ L) (X\L) := by
  have K := zRank_contract_add M (hLX.trans hX) (sdiff_subset_sdiff_left hX : X\L⊆M.E\L)
  rw [sdiff_union_of_subset hLX] at K
  have N := ncard_sdiff_add_ncard_of_subset hLX
  have B : zCard (X\L)+zCard L=zCard X := by
    simp only [zCard_ncard]
    exact_mod_cast N
  unfold rankDeficit
  omega

theorem receiver_tight_pull_preparation (M : Matroid E) {B H L G : Set E}
    (hHE : H⊆M.E) (hL : L.Nonempty) (hLG : FullLoss M B H L)
    (hG : TightFullLoss M B H G) (hproper : G⊂H)
    (h0 : ¬FullLoss M B H ∅)
    (dL : rankDeficit M L≤1)
    (loL : ∀ X⊆L,X.Nonempty → rankDeficit M L≤ rankDeficit M X)
    (loH : ∀ X⊆H,X.Nonempty → rankDeficit M H≤ rankDeficit M X)
    (strictExt : ∀ X ⊂ (H\L),
      rankDeficit (M ／ L) (H\L)< rankDeficit (M ／ L) X) :
    L∪G=H ∧ L∩G⊂L ∧ (L∩G).Nonempty ∧ FullLoss M B H (L∩G) ∧
      rankDeficit M (L∩G)=rankDeficit M L ∧
      zRank M L+zRank M G=zRank M (L∩G)+zRank M H := by
  have hLH := hLG.1
  have hGH := hG.2.1.1
  have hs : L∪G⊆H := union_subset hLH hGH
  have h := rankDeficit_modular_card M L G
  have rs := zRank_submod M L G
  change zRank M (L∩G)+zRank M (L∪G)≤zRank M L+zRank M G at rs
  have hb := loH (L∪G) hs (hL.mono subset_union_left)
  have he := hG.2.2
  have ne : (L∩G).Nonempty := by
    by_contra hn
    have e := Set.not_nonempty_iff_eq_empty.mp hn
    have z : rankDeficit M (L∩G)=0 := by rw [e]; simp [rankDeficit,zCard,zRank]
    have m : zRank M L+zRank M G=zRank M (L∩G)+zRank M (L∪G) := by omega
    exact h0 (e ▸ fullLoss_inter_of_modular M B H hLG hG.2.1 m)
  have ha := loL (L∩G) inter_subset_left ne
  have m : zRank M L+zRank M G=zRank M (L∩G)+zRank M (L∪G) := by omega
  have eL : rankDeficit M (L∩G)=rankDeficit M L := by omega
  have eH : rankDeficit M (L∪G)=rankDeficit M H := by omega
  have exactH : L∪G=H := by
    by_contra ineq
    have ss : (L∪G)\L⊂H\L := by
      apply (sdiff_subset_sdiff_left hs).ssubset_of_ne
      intro q
      have K := congrArg (fun X=>X∪L) q
      rw [sdiff_union_of_subset subset_union_left,sdiff_union_of_subset hLH] at K
      exact ineq K
    have C := strictExt _ ss
    have r₁ := rankDeficit_contract_decompose M (subset_union_left : L⊆L∪G) (hs.trans hHE)
    have r₂ := rankDeficit_contract_decompose M hLH hHE
    omega
  have properJ : L∩G⊂L := inter_subset_left.ssubset_of_ne (by
    intro e
    have hl : L⊆G := e ▸ inter_subset_right
    exact hproper.ne ((union_eq_right.mpr hl).symm.trans exactH))
  exact ⟨exactH,properJ,ne,fullLoss_inter_of_modular M B H hLG hG.2.1 m,eL,exactH ▸ m⟩

theorem receiver_tight_push (M : Matroid E) {B L D X : Set E}
    (hd : Disjoint L (B∪D)) (he : L∪(B∪D)=M.E)
    (hX : TightFullLoss M (B∪D) L X) (hproper : X⊂L) :
    TightFullLoss M B (L∪D) (X∪D) ∧ X∪D⊂L∪D := by
  let P := B∪D
  let H := L∪D
  have lg : L⊆M.E := he ▸ subset_union_left
  have dg : D⊆M.E := subset_union_right.trans (he ▸ subset_union_right)
  have pg : P⊆M.E := he ▸ subset_union_right
  have xg : X⊆M.E := hproper.subset.trans lg
  have disD : Disjoint L D := hd.mono_right subset_union_right
  have hdX : D⊆M.E\X := fun i hi=>⟨dg hi,fun hx=>disjoint_left.mp disD (hproper.subset hx) hi⟩
  have hdL : D⊆M.E\L := fun i hi=>⟨dg hi,fun hx=>disjoint_left.mp disD hx hi⟩
  have hpX : P⊆M.E\X := fun i hi=>⟨pg hi,fun hx=>disjoint_left.mp hd (hproper.subset hx) hi⟩
  have hpL : P⊆M.E\L := fun i hi=>⟨pg hi,fun hx=>disjoint_left.mp hd hx hi⟩
  have dEq := fullLoss_exterior_contraction_ranks M hX.2.1 (subset_union_right : D⊆P) hd he
  have pEq := fullLoss_exterior_contraction_ranks M hX.2.1 (Subset.rfl : P⊆P) hd he
  have rdX := zRank_contract_add M xg hdX
  have rdL := zRank_contract_add M lg hdL
  have rpX := zRank_contract_add M xg hpX
  have rpL := zRank_contract_add M lg hpL
  rw [union_comm D X,dEq] at rdX
  rw [union_comm D L] at rdL
  rw [union_comm P X,pEq] at rpX
  rw [union_comm P L] at rpL
  have cap (K : Set E) : (K∪D)∪B=K∪P := by ext i; simp only [P,mem_union]; tauto
  have loss : FullLoss M B (L∪D) (X∪D) := by
    refine ⟨union_subset_union hproper.subset Subset.rfl,?_⟩
    unfold rankLoss
    rw [cap,cap]
    omega
  have left : (X∪D)\X=D := by
    ext x; have K := (disjoint_left.mp disD) (a:=x); have H : x∈X→x∈L := fun h=>hproper.subset h
    simp only [mem_sdiff,mem_union]
    tauto
  have right : (L∪D)\L=D := by
    ext x; have K := (disjoint_left.mp disD) (a:=x)
    simp only [mem_sdiff,mem_union]
    tauto
  have Hx := rankDeficit_contract_decompose M (subset_union_left : X⊆X∪D) (union_subset xg dg)
  have Hl := rankDeficit_contract_decompose M (subset_union_left : L⊆L∪D) (union_subset lg dg)
  rw [left] at Hx
  rw [right] at Hl
  have dz : rankDeficit (M ／ X) D=rankDeficit (M ／ L) D := by
    unfold rankDeficit
    rw [dEq]
  have dep := hX.2.2
  have e : rankDeficit M (X∪D)=rankDeficit M (L∪D) := by omega
  have strict : X∪D ⊂ L∪D := by
    apply loss.1.ssubset_of_ne
    intro K
    obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset hproper
    have H : i∈X∪D := K.symm ▸ (mem_union_left D hi)
    exact H.elim hn (disjoint_left.mp disD hi)
  exact ⟨⟨hX.1.mono subset_union_left,loss,e⟩,strict⟩

theorem receiver_fullLoss_pull (M : Matroid E) {B L D J : Set E}
    (hd : Disjoint L (B∪D)) (hb : Disjoint B D) (he : L∪(B∪D)=M.E)
    (hj : J⊆L) (hJ : FullLoss M B (L∪D) J)
    (mod : zRank M L+zRank M (J∪D)=zRank M J+zRank M (L∪D))
    (split : zRank (M ／ L) (B∪D)=zRank (M ／ L) B+zRank (M ／ L) D) :
    FullLoss M (B∪D) L J := by
  let P := B∪D
  let H := L∪D
  have lg : L⊆M.E := he ▸ subset_union_left
  have pg : P⊆M.E := he ▸ subset_union_right
  have bg : B⊆M.E := subset_union_left.trans pg
  have dg : D⊆M.E := subset_union_right.trans pg
  have jg : J⊆M.E := hj.trans lg
  have dL : D⊆M.E\L := fun i hi=>⟨dg hi,fun hl=>disjoint_left.mp hd hl (Or.inr hi)⟩
  have bL : B⊆M.E\L := fun i hi=>⟨bg hi,fun hl=>disjoint_left.mp hd hl (Or.inl hi)⟩
  have pL : P⊆M.E\L := union_subset bL dL
  have dJ : D⊆M.E\J := dL.trans (sdiff_subset_sdiff_right hj)
  have pJ : P⊆M.E\J := pL.trans (sdiff_subset_sdiff_right hj)
  have dEq : zRank (M ／ J) D=zRank (M ／ L) D := by
    have H := zRank_contract_add M jg dJ
    have K := zRank_contract_add M lg dL
    rw [union_comm D J] at H
    rw [union_comm D L] at K
    omega
  have Hdis : Disjoint H B := by
    refine disjoint_union_left.mpr ⟨hd.mono_right subset_union_left,hb.symm⟩
  have Hground : H∪B=M.E := by
    change (L∪D)∪B=M.E
    rw [union_assoc,union_comm D B,he]
  have bEq := fullLoss_exterior_contraction_ranks M hJ (Subset.rfl : B⊆B) Hdis Hground
  have bEq' : zRank (M ／ H) B=zRank (M ／ L) B := by
    have H₀ := zRank_contract_add (M ／ L) dL (show B⊆(M ／ L).E\D from
      fun i hi=>⟨bL hi,fun h=>disjoint_left.mp hb hi h⟩)
    rw [contract_contract,split] at H₀
    exact add_right_cancel H₀
  have low : zRank (M ／ L) P≤zRank (M ／ J) P := by
    have H₀ := receiver_exterior_rank_ge (M ／ J)
      (show L\J⊆(M ／ J).E from sdiff_subset_sdiff_left lg)
      (empty_subset (L\J))
      (show P⊆(M ／ J).E\(L\J) from fun i hi=>⟨pJ hi,fun h=>(pL hi).2 h.1⟩)
    have e : J∪(L\J)=L := by rw [union_comm,sdiff_union_of_subset hj]
    rw [contract_contract,e] at H₀
    simpa [zRank] using H₀
  have upper := zRank_submod (M ／ J) B D
  change zRank (M ／ J) (B∩D)+zRank (M ／ J) P≤zRank (M ／ J) B+zRank (M ／ J) D at upper
  rw [Set.disjoint_iff_inter_eq_empty.mp hb,show zRank (M ／ J) ∅=0 by simp [zRank],zero_add,bEq,bEq',dEq] at upper
  have equal : zRank (M ／ J) P=zRank (M ／ L) P := le_antisymm (by exact split ▸ upper) low
  have H₀ := zRank_contract_add M jg pJ
  have H₁ := zRank_contract_add M lg pL
  rw [union_comm P J] at H₀
  rw [union_comm P L] at H₁
  refine ⟨hj,?_⟩
  unfold rankLoss
  change zRank M J+zRank M P-zRank M (J∪P)=zRank M L+zRank M P-zRank M (L∪P)
  omega

theorem receiver_tight_pull (M : Matroid E) {B L D G : Set E}
    (hd : Disjoint L (B∪D)) (hb : Disjoint B D) (he : L∪(B∪D)=M.E)
    (hL : L.Nonempty) (hLG : FullLoss M B (L∪D) L)
    (hG : TightFullLoss M B (L∪D) G) (hproper : G⊂L∪D)
    (h0 : ¬FullLoss M B (L∪D) ∅)
    (dL : rankDeficit M L≤1)
    (loL : ∀ X⊆L,X.Nonempty → rankDeficit M L≤ rankDeficit M X)
    (loH : ∀ X⊆L∪D,X.Nonempty → rankDeficit M (L∪D)≤ rankDeficit M X)
    (strictExt : ∀ X ⊂ D, rankDeficit (M ／ L) D< rankDeficit (M ／ L) X)
    (split : zRank (M ／ L) (B∪D)=zRank (M ／ L) B+zRank (M ／ L) D) :
    TightFullLoss M (B∪D) L (L∩G) ∧ L∩G⊂L := by
  have H : L∪D⊆M.E := he ▸ union_subset subset_union_left (subset_union_right.trans subset_union_right)
  have d : (L∪D)\L=D := by
    ext x
    have H := (disjoint_left.mp hd) (a:=x)
    simp only [mem_sdiff,mem_union] at *
    tauto
  have ⟨eq,hJ,ne,loss,deficit,mod⟩ := receiver_tight_pull_preparation M H hL hLG hG
    hproper h0 dL loL loH (by rwa [d])
  have e : (L∩G)∪D=G := by
    ext x
    have H := (@Set.Subset.antisymm_iff _ (L∪G) (L∪D)).mp eq
    have J := @H.1 x
    have K := @H.2 x
    have Hd := (disjoint_left.mp hd) (a:=x)
    have Gs : x∈G→x∈L∪D := fun hx=>hG.2.1.1 hx
    simp only [mem_union,mem_inter_iff] at *
    tauto
  have J := receiver_fullLoss_pull M hd hb he (inter_subset_left : L∩G⊆L) loss
    (by rw [e]; exact mod) split
  exact ⟨⟨ne,J,deficit⟩,hJ⟩

theorem receiver_tight_occupation (M : Matroid E) {B L D T : Set E}
    (hd : Disjoint L (B∪D)) (hb : Disjoint B D) (he : L∪(B∪D)=M.E)
    (hL : L.Nonempty) (hLG : FullLoss M B (L∪D) L)
    (h0 : ¬FullLoss M B (L∪D) ∅)
    (dL : rankDeficit M L≤1) (hT : T⊆L)
    (loL : ∀ X⊆L,X.Nonempty → rankDeficit M L≤ rankDeficit M X)
    (loH : ∀ X⊆L∪D,X.Nonempty → rankDeficit M (L∪D)≤ rankDeficit M X)
    (strictExt : ∀ X ⊂ D, rankDeficit (M ／ L) D< rankDeficit (M ／ L) X)
    (split : zRank (M ／ L) (B∪D)=zRank (M ／ L) B+zRank (M ／ L) D) :
    tightOccupation M B (L∪D) T=tightOccupation M (B∪D) L T := by
  classical
  unfold tightOccupation
  have E :
    (∀ X,TightFullLoss M B (L∪D) X→T⊆X→L∪D⊆X) ↔
      (∀ X,TightFullLoss M (B∪D) L X→T⊆X→L⊆X) := by
    constructor
    · intro h X hX tx
      by_contra hn
      have strict : X⊂L := ssubset_iff_subset_not_subset.mpr ⟨hX.2.1.1,hn⟩
      have ask := receiver_tight_push M hd he hX strict
      exact ask.2.not_ge (h _ ask.1 (tx.trans subset_union_left))
    · intro h X hX tx
      by_contra hn
      have strict : X⊂L∪D := ssubset_iff_subset_not_subset.mpr ⟨hX.2.1.1,hn⟩
      have ask := receiver_tight_pull M hd hb he hL hLG hX strict h0 dL loL loH strictExt split
      exact ask.2.not_ge (h _ ask.1 (subset_inter hT tx))
  simp only [E]

theorem receiver_outside_occupation_zero (M : Matroid E) {B L D T : Set E}
    (hd : Disjoint L (B∪D)) (he : L∪(B∪D)=M.E) (hT : T⊆D)
    (h : tightOccupation M (B∪D) L ∅=0) :
    tightOccupation M B (L∪D) T=0 := by
  classical
  unfold tightOccupation at h ⊢
  have K : ¬∀ X,TightFullLoss M (B∪D) L X→(∅ : Set E)⊆X→L⊆X := by
    intro ht
    rw [ite_eq_left ht] at h
    norm_num at h
  apply ite_eq_right
  intro hi
  apply K
  intro X hx _
  by_contra hn
  have strict : X⊂L := ssubset_iff_subset_not_subset.mpr ⟨hx.2.1.1,hn⟩
  have H := receiver_tight_push M hd he hx strict
  exact H.2.not_ge (hi _ H.1 (hT.trans subset_union_right))

#print axioms receiver_outside_occupation_zero
#print axioms receiver_tight_occupation
#print axioms receiver_fullLoss_pull
#print axioms receiver_tight_push
#print axioms receiver_tight_pull_preparation
end KiwiLean.Speyer.Structure.Penultimate
