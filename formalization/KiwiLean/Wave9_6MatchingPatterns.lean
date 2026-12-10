module

public import KiwiLean.Wave9_6MatchingLabels
public import KiwiLean.Wave9_6MatchingNearSpanning
import Mathlib.Tactic.FinCases

/-! Turn the finite label patterns into forced edge-colour constraints. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The colour on one of the six joins of the split pattern. -/
def splitJoin (i j : Fin 4) : Fin 3 :=
  if i.val/2=j.val/2 then 0 else if i.val%2=j.val%2 then 1 else 2

def splitRepresentative {Λ : Type*} (a a' b b' c c' : Λ) (i : Fin 4) (k : Fin 3) : Λ :=
  if k=0 then (if i.val/2=0 then a else a')
  else if k=1 then (if i.val%2=0 then b else b')
  else if i=0 ∨ i=3 then c else c'

private theorem split_shared {Λ : Type*} {a a' b b' c c' : Λ}
    (ha : a≠a') (hb : b≠b') (hc : c≠c') {i j : Fin 4} (hij : i≠j) (k : Fin 3)
    (hk : splitRepresentative a a' b b' c c' i k=splitRepresentative a a' b b' c c' j k) :
    k=splitJoin i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [splitRepresentative,splitJoin,ha,ha.symm,hb,hb.symm,hc,hc.symm] at hij hk ⊢

private theorem split_type_inj {Λ : Type*} {a a' b b' c c' : Λ}
    (ha : a≠a') (hb : b≠b') {i j : Fin 4}
    (hij : splitRepresentative a a' b b' c c' i=splitRepresentative a a' b b' c c' j) :
    i=j := by
  have h₀ := congrFun hij 0
  have h₁ := congrFun hij 1
  fin_cases i <;> fin_cases j <;> simp [splitRepresentative,ha,ha.symm,hb,hb.symm] at h₀ h₁ ⊢

/-- The four parts partition the region, and every present cross-part edge
has its prescribed split colour. -/
structure SplitParts (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3)) where
  part : Fin 4→Finset V
  inside : ∀ i : Fin 4, part i⊆S
  cover : ∀ x∈S, ∃ i : Fin 4, x∈part i
  disjoint : ∀ i j : Fin 4, i≠j → Disjoint (part i) (part j)
  join : ∀ i j : Fin 4, i≠j → ∀ x∈part i, ∀ y∈part j,
    G.colour x y≠none → G.adj (σ (splitJoin i j)) x y

omit [Fintype V] [DecidableEq V] in
theorem split_label_parts_with_types (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3))
    (hS : SplitLabelPattern (fun x => componentLabel G x ∘ σ) S) :
    ∃ (P : SplitParts G S σ) (a a' b b' c c' : Set V), ∀ i, ∀ x ∈ P.part i,
      componentLabel G x ∘ σ = splitRepresentative a a' b b' c c' i := by
  classical
  obtain ⟨a,a',b,b',c,c',ha,hb,hc,h⟩ := hS
  let R := splitRepresentative a a' b b' c c'
  let L (x : V) := componentLabel G x ∘ σ
  let P (i : Fin 4) := S.filter fun x => L x=R i
  have hcover (x : V) (hx : x∈S) : ∃ i : Fin 4, L x=R i := by
    rcases h x hx with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
    · refine ⟨0,funext fun k => ?_⟩
      fin_cases k <;> first | exact h₀ | exact h₁ | exact h₂
    · refine ⟨1,funext fun k => ?_⟩
      fin_cases k <;> first | exact h₀ | exact h₁ | exact h₂
    · refine ⟨2,funext fun k => ?_⟩
      fin_cases k <;> first | exact h₀ | exact h₁ | exact h₂
    · refine ⟨3,funext fun k => ?_⟩
      fin_cases k <;> first | exact h₀ | exact h₁ | exact h₂
  refine ⟨⟨P,fun i => filter_subset _ _,fun x hx => ?_,?_,?_⟩,a,a',b,b',c,c',?_⟩
  · obtain ⟨i,hi⟩ := hcover x hx
    exact ⟨i,mem_filter.mpr ⟨hx,hi⟩⟩
  · intro i j hij
    refine disjoint_left.mpr fun x hx hy => hij ?_
    exact split_type_inj ha hb ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · intro i j hij x hx y hy hxy
    cases hh : G.colour x y with
    | none => exact (hxy hh).elim
    | some k =>
      have same : componentLabel G x k=componentLabel G y k :=
        (componentLabel_iff G x y k).mpr (Relation.ReflTransGen.single hh)
      have eq : L x (σ.symm k)=L y (σ.symm k) := by
        simpa only [L,Function.comp_apply,Equiv.apply_symm_apply] using same
      rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at eq
      have hk := split_shared ha hb hc hij (σ.symm k) eq
      have hc' := congrArg σ hk
      simpa only [Equiv.apply_symm_apply,ColourGraph.adj,← hc'] using hh
  · exact fun i x hx => (mem_filter.mp hx).2

omit [Fintype V] [DecidableEq V] in
theorem split_label_parts (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3))
    (hS : SplitLabelPattern (fun x => componentLabel G x ∘ σ) S) :
    Nonempty (SplitParts G S σ) := by
  obtain ⟨P,_⟩ := split_label_parts_with_types G S σ hS
  exact ⟨P⟩

/-- On a large split join, its component contains both parts. An internal edge
of the join colour then creates a triangle in that component. -/
theorem split_join_nonbipartite (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    {S : Finset V} {σ : Equiv.Perm (Fin 3)} (P : SplitParts G S σ)
    {i j : Fin 4} (hij : i≠j) (hi : 2*b+2<(P.part i).card) (hj : 2*b+2<(P.part j).card)
    {x y : V} (hx : x∈P.part i) (hy : y∈P.part i) (hxy : G.adj (σ (splitJoin i j)) x y) :
    ∃ C : ColourComponent V, C.c=σ (splitJoin i j) ∧
      (∀ w∈P.part i ∪ P.part j, w∈C.carrier G) ∧ ¬Bipartite (C.rel G) := by
  obtain ⟨C,hC,hall⟩ := dense_join_component G hb _ _ _ hi hj (P.join i j hij)
  obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y (P.part j) hj
  refine ⟨C,hC,hall,?_⟩
  rintro ⟨q,hq⟩
  have he₀ := hq (show C.rel G x y from ⟨hall x (mem_union_left _ hx),hC.symm ▸ hxy⟩)
  have he₁ := hq (show C.rel G x z from
    ⟨hall x (mem_union_left _ hx),hC.symm ▸ P.join i j hij x hx z hz hxz⟩)
  have he₂ := hq (show C.rel G y z from
    ⟨hall y (mem_union_left _ hy),hC.symm ▸ P.join i j hij y hy z hz hyz⟩)
  have hn (a b c : Bool) (ha : a≠b) (hb : a≠c) (hc : b≠c) : False := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact hn _ _ _ he₀ he₁ he₂

/-- In the universal branch, the checked near-spanning argument gives the
eligible matching with the explicit accumulated loss. -/
theorem universal_label_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (S : Finset V) (σ : Equiv.Perm (Fin 3)) (hs : 4*b+4<S.card)
    (hS : UniversalLabelPattern (fun x => componentLabel G x ∘ σ) S) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ S.card≤3*M.card+12*b+12 := by
  obtain ⟨i,a,ha⟩ := hS
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
  let C : ColourComponent V := ⟨σ i,x⟩
  have hsub : S⊆C.on G univ := by
    intro y hy
    apply ColourComponent.mem_on.mpr
    refine ⟨mem_univ _,(componentLabel_iff G x y (σ i)).mp ?_⟩
    exact (ha x hx).trans (ha y hy).symm
  have hsz := card_le_card hsub
  obtain ⟨C',D,M,he,hm,_,hsz'⟩ := near_spanning_eligible_matching G hb C (by omega)
  exact ⟨C',D,M,he,hm,by omega⟩


/-- Three main components. In the region, each vertex is missing at most one
main component, and the respective missing-vertex sets are the private parts. -/
structure ThreeParts (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3)) where
  part : Fin 3→Finset V
  main : Fin 3→ColourComponent V
  inside : ∀ i : Fin 3, part i⊆S
  colour : ∀ i : Fin 3, (main i).c=σ i
  disjoint : ∀ i j : Fin 3, i≠j → Disjoint (part i) (part j)
  in_main : ∀ i : Fin 3, ∀ x∈S, x∈(main i).carrier G ↔ x∉part i

private def mainLabel {Λ : Type*} (a b c : Λ) (i : Fin 3) : Λ :=
  if i=0 then a else if i=1 then b else c

private theorem two_main_labels {Λ : Type*} {a b c : Λ} {f : Fin 3→Λ}
    (h : (f 0=a ∧ f 1=b) ∨ (f 0=a ∧ f 2=c) ∨ (f 1=b ∧ f 2=c))
    {i j : Fin 3} (hij : i≠j) (hi : f i≠mainLabel a b c i) :
    f j=mainLabel a b c j := by
  fin_cases i <;> fin_cases j <;> simp [mainLabel] at hij hi ⊢ <;> grind

omit [Fintype V] [DecidableEq V] in
theorem three_label_parts (G : ColourGraph V) (S : Finset V) (σ : Equiv.Perm (Fin 3))
    (hS : ThreeLabelPattern (fun x => componentLabel G x ∘ σ) S) :
    UniversalLabelPattern (fun x => componentLabel G x ∘ σ) S ∨ Nonempty (ThreeParts G S σ) := by
  classical
  obtain ⟨a,b,c,h⟩ := hS
  let L (x : V) := componentLabel G x ∘ σ
  let label := mainLabel a b c
  let P (i : Fin 3) := S.filter fun x => L x i≠label i
  by_cases hn : ∃ i : Fin 3, ¬ (P i).Nonempty
  · obtain ⟨i,hi⟩ := hn
    refine Or.inl ⟨i,label i,fun x hx => ?_⟩
    by_contra hd
    exact hi ⟨x,mem_filter.mpr ⟨hx,hd⟩⟩
  · have hw (i : Fin 3) : ∃ x∈S, L x i=label i := by
      have hex : ∃ j : Fin 3, j≠i := (by decide : ∀ i : Fin 3, ∃ j : Fin 3, j≠i) i
      obtain ⟨j,hj⟩ := hex
      obtain ⟨x,hx⟩ := of_not_not (fun h => hn ⟨j,h⟩)
      have hxS := (mem_filter.mp hx).1
      exact ⟨x,hxS,two_main_labels (h x hxS) hj (mem_filter.mp hx).2⟩
    let C (i : Fin 3) : ColourComponent V := ⟨σ i,(hw i).choose⟩
    refine Or.inr ⟨⟨P,C,fun _ => filter_subset _ _,fun _ => rfl,?_,?_⟩⟩
    · intro i j hij
      refine disjoint_left.mpr fun x hx hy => ?_
      exact (mem_filter.mp hy).2 (two_main_labels (h x (mem_filter.mp hx).1) hij
        (mem_filter.mp hx).2)
    · intro i x hx
      change x∈componentLabel G ((hw i).choose) (σ i) ↔ x∉P i
      rw [←componentLabel_iff,mem_filter]
      have hr : L ((hw i).choose) i=label i := (hw i).choose_spec.2
      change L ((hw i).choose) i=L x i ↔ ¬(x∈S ∧ L x i≠label i)
      rw [hr]
      simp [hx,eq_comm]

/-- The union of the two main components containing the private part i. -/
def ThreeParts.cutRel {G : ColourGraph V} {S : Finset V} {σ : Equiv.Perm (Fin 3)}
    (P : ThreeParts G S σ) (i : Fin 3) (x y : V) : Prop :=
  ∃ k : Fin 3, k≠i ∧ (P.main k).rel G x y

omit [Fintype V] in
theorem ThreeParts.cut_colour {G : ColourGraph V} {S : Finset V} {σ : Equiv.Perm (Fin 3)}
    (P : ThreeParts G S σ) (i : Fin 3) {x y : V} (hx : x∈P.part i)
    (hy : y∈S\P.part i) (hp : G.colour x y≠none) : P.cutRel i x y := by
  cases he : G.colour x y with
  | none => exact (hp he).elim
  | some c =>
    let k := σ.symm c
    have hcol : (P.main k).c=c := by rw [P.colour]; exact σ.apply_symm_apply c
    have hadj : G.adj (P.main k).c x y := hcol.symm ▸ he
    have hk : k≠i := by
      intro hn
      have hy' : y∈(P.main k).carrier G := hn.symm ▸
        (P.in_main i y (mem_sdiff.mp hy).1).mpr (mem_sdiff.mp hy).2
      have hx' : x∈(P.main k).carrier G := (P.main k).mem_of_adj hy' (G.adj_symm hadj)
      exact ((P.in_main i x (P.inside i hx)).mp (hn ▸ hx')) hx
    have hxp : x∉P.part k := fun h => disjoint_left.mp (P.disjoint i k hk.symm) hx h
    exact ⟨k,hk,(P.in_main k x (P.inside i hx)).mpr hxp,hadj⟩

omit [Fintype V] [DecidableEq V] in
private theorem cutRel_symm {G : ColourGraph V} {S : Finset V} {σ : Equiv.Perm (Fin 3)}
    (P : ThreeParts G S σ) {i : Fin 3} {x y : V} (h : P.cutRel i x y) : P.cutRel i y x := by
  obtain ⟨k,hk,hm,he⟩ := h
  exact ⟨k,hk,(P.main k).mem_of_adj hm he,G.adj_symm he⟩

private theorem same_side_of_common (p q r : Bool) (hp : p≠r) (hq : q≠r) : p=q := by
  cases p <;> cases q <;> cases r <;> simp_all

/-- If the two-colour cut is bipartite, its dense cut determines the parity
of each side, with consequences for the internal colours. -/
theorem ThreeParts.bipartite_cut_constraints {G : ColourGraph V} {S : Finset V}
    {σ : Equiv.Perm (Fin 3)} (P : ThreeParts G S σ) {b : ℕ} (hb : G.HasMissingBound b)
    (i : Fin 3) (hi : 2*b+2 < (P.part i).card) (he : 2*b+2 < (S\P.part i).card)
    (hbip : Bipartite (P.cutRel i)) :
    (∀ x∈P.part i, ∀ y∈P.part i, G.colour x y≠none → G.adj (σ i) x y) ∧
    (∀ x∈S\P.part i, ∀ y∈S\P.part i,
      (∀ j : Fin 3, ¬(x∈P.part j ∧ y∈P.part j)) →
      G.colour x y≠none → (P.main i).rel G x y) := by
  obtain ⟨p,hp⟩ := hbip
  have hinside (x y : V) (hx : x∈P.part i) (hy : y∈P.part i) : p x=p y := by
    obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y (S\P.part i) he
    exact same_side_of_common _ _ _ (hp (P.cut_colour i hx hz hxz))
      (hp (P.cut_colour i hy hz hyz))
  have houtside (x y : V) (hx : x∈S\P.part i) (hy : y∈S\P.part i) : p x=p y := by
    obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y (P.part i) hi
    exact same_side_of_common _ _ _
      (hp (cutRel_symm P (P.cut_colour i hz hx (by rwa [G.symm]))))
      (hp (cutRel_symm P (P.cut_colour i hz hy (by rwa [G.symm]))))
  constructor
  · intro x hx y hy hv
    cases hh : G.colour x y with
    | none => exact (hv hh).elim
    | some c =>
      let k := σ.symm c
      have hc : (P.main k).c=c := by rw [P.colour]; exact σ.apply_symm_apply c
      have hxy : G.adj (P.main k).c x y := hc.symm ▸ hh
      by_cases hki : k=i
      · have hc' : (P.main i).c=c := hki ▸ hc
        rw [P.colour] at hc'
        exact hc'.symm ▸ hh
      · have hm := (P.in_main k x (P.inside i hx)).mpr
          (fun h => disjoint_left.mp (P.disjoint i k (Ne.symm hki)) hx h)
        exact (hp (show P.cutRel i x y from ⟨k,hki,hm,hxy⟩) (hinside x y hx hy)).elim
  · intro x hx y hy hnot hv
    cases hh : G.colour x y with
    | none => exact (hv hh).elim
    | some c =>
      let k := σ.symm c
      have hc : (P.main k).c=c := by rw [P.colour]; exact σ.apply_symm_apply c
      have hxy : G.adj (P.main k).c x y := hc.symm ▸ hh
      by_cases hki : k=i
      · exact ⟨(P.in_main i x (mem_sdiff.mp hx).1).mpr (mem_sdiff.mp hx).2,hki ▸ hxy⟩
      · have hm : x∈(P.main k).carrier G := by
          by_cases hx' : x∈P.part k
          · have hym := (P.in_main k y (mem_sdiff.mp hy).1).mpr
              (fun hym => hnot k ⟨hx',hym⟩)
            exact (P.main k).mem_of_adj hym (G.adj_symm hxy)
          · exact (P.in_main k x (mem_sdiff.mp hx).1).mpr hx'
        exact (hp (show P.cutRel i x y from ⟨k,hki,hm,hxy⟩) (houtside x y hx hy)).elim

#print axioms three_label_parts
#print axioms ThreeParts.cut_colour
#print axioms ThreeParts.bipartite_cut_constraints


/-- Reserve just enough internal matching edges to make up for the size of
the far side, then use the dense join. The target loses at most b edges. -/
theorem reserve_join_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    (E : V→V→Prop) (A B : Finset V) (hd : Disjoint A B)
    (hE : ∀ x∈A, ∀ y∈B, G.colour x y≠none → E x y)
    (M : Finset (V×V)) (hM : IsMatching E M) (hu : used M⊆A) (t : ℕ)
    (htA : t≤A.card) (htN : 2*t≤A.card+B.card) (htM : t≤M.card+B.card) :
    ∃ N : Finset (V×V), IsMatching E N ∧ used N⊆A∪B ∧ t≤N.card+b := by
  let r := t-B.card
  have hrc : r≤M.card := by dsimp only [r]; omega
  obtain ⟨J,hJM,hJc⟩ := exists_subset_card_eq hrc
  have hJ := hM.subset hJM
  have hJsub := (used_mono hJM).trans hu
  let R := A\used J
  have hR : R.card+2*r=A.card := by
    rw [←hJc,←hJ.card_used]
    exact card_sdiff_add_card_eq_card hJsub
  have hrl : t≤r+min R.card B.card := by
    have h₁ : t≤r+R.card := by dsimp only [r] at hR ⊢; omega
    have h₂ : t≤r+B.card := by dsimp only [r]; omega
    omega
  obtain ⟨K,hK,-,hKsub,hKc⟩ := dense_join_matching G hb E R B (hd.mono_left sdiff_subset)
    (fun x hx y hy hp => hE x (mem_sdiff.mp hx).1 y hy hp)
  have hdis : Disjoint (used J) (used K) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp (hKsub hy) with h | h
    · exact (mem_sdiff.mp h).2 hx
    · exact disjoint_left.mp hd (hJsub hx) h
  obtain ⟨hN,hNc⟩ := hJ.union hK hdis
  refine ⟨J∪K,hN,?_,by omega⟩
  rw [used_union]
  exact union_subset (hJsub.trans subset_union_left)
    (hKsub.trans (union_subset_union sdiff_subset (Subset.refl _)))

#print axioms reserve_join_matching

#print axioms split_label_parts
#print axioms split_join_nonbipartite
#print axioms universal_label_matching
end
end KiwiLean.Wave9_6
