module

public import KiwiLean.Wave9_6MatchingPatterns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Matching scores for the split four-part case. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset

def splitCredit (v : Fin 4 → Fin 4 → ℕ) (i l : Fin 4) : ℕ :=
  ∑ j : Fin 4, if j=i ∨ j=l then 0 else v i j

def splitScore (a : Fin 4 → ℕ) (v : Fin 4 → Fin 4 → ℕ) (i l : Fin 4) : ℕ :=
  if i=l then 0 else a i+splitCredit v i l

private theorem sum_splitScore (a : Fin 4 → ℕ) (v : Fin 4 → Fin 4 → ℕ) :
    (∑ i : Fin 4, ∑ l : Fin 4, splitScore a v i l) =
      3*(∑ i, a i)+2*(∑ i : Fin 4, ∑ j : Fin 4, if i=j then 0 else v i j) := by
  simp [splitScore,splitCredit,Fin.sum_univ_succ]
  ring

/-- The small-part score averaging with explicit allowance for imperfect
internal matchings. The winning score belongs to a pair with positive credit. -/
theorem small_split_score (a : Fin 4→ℕ) (v : Fin 4→Fin 4→ℕ) (n b : ℕ)
    (ha : ∑ i, a i=n) (hs : ∀ i, 3*a i≤n)
    (hV : n≤2*(∑ i : Fin 4, ∑ j : Fin 4, if i=j then 0 else v i j)+4*b+4)
    (hpos : ∃ i j : Fin 4, i≠j ∧ 0<v i j) :
    ∃ i l : Fin 4, i≠l ∧ 0<splitCredit v i l ∧ n≤3*splitScore a v i l+12*b+12 := by
  classical
  obtain ⟨i,j,hij,hv⟩ := hpos
  have hex : ∃ l : Fin 4, i≠l ∧ j≠l :=
    (by decide : ∀ i j : Fin 4, ∃ l : Fin 4, i≠l ∧ j≠l) i j
  obtain ⟨l,hil,hjl⟩ := hex
  have hcredit : 0<splitCredit v i l := by
    have h := single_le_sum (f := fun k : Fin 4 => if k=i ∨ k=l then 0 else v i k)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [ite_eq_right (not_or_intro hij.symm hjl)] at h
    exact hv.trans_le h
  by_contra hNo
  let w := 12*b+13
  have hle (k s : Fin 4) :
      3*splitScore a v k s+(if (k,s)=(i,l) then w else 0) ≤ if k=s then 0 else n := by
    by_cases he : (k,s)=(i,l)
    · have hki : k=i := congrArg Prod.fst he
      have hsl : s=l := congrArg Prod.snd he
      subst k
      subst s
      have hh := Nat.lt_of_not_ge (fun h => hNo ⟨i,l,hil,hcredit,h⟩)
      rw [ite_eq_left (show (i,l)=(i,l) from rfl),ite_eq_right hil]
      dsimp only [w]
      omega
    · rw [ite_eq_right he,add_zero]
      by_cases hks : k=s
      · simp [splitScore,hks]
      · rw [ite_eq_right hks]
        by_cases hcr : splitCredit v k s=0
        · simpa [splitScore,hks,hcr] using hs k
        · have hc := Nat.pos_of_ne_zero hcr
          have hh := Nat.lt_of_not_ge (fun h => hNo ⟨k,s,hks,hc,h⟩)
          omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin 4 × Fin 4))) (fun q _ => hle q.1 q.2)
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ _),Fintype.sum_prod_type,
    sum_splitScore,ha] at hsum
  have hr : (∑ q : Fin 4×Fin 4, if q.1=q.2 then 0 else n) = 12*n := by
    have hq (q : Fin 4×Fin 4) : (if q.1=q.2 then 0 else n) =
        n*(if q.1=q.2 then 0 else 1) := by split_ifs <;> simp
    simp_rw [hq]
    rw [← mul_sum,show (∑ q : Fin 4×Fin 4, if q.1=q.2 then 0 else 1)=12 by decide,Nat.mul_comm]
  rw [hr] at hsum
  dsimp only [w] at hsum
  omega


private theorem splitJoin_symm (i j : Fin 4) : splitJoin i j=splitJoin j i :=
  (by decide : ∀ i j : Fin 4, splitJoin i j=splitJoin j i) i j

private theorem splitJoin_distinct (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    splitJoin i j≠splitJoin i k :=
  (by decide : ∀ i j k : Fin 4, i≠j → i≠k → j≠k → splitJoin i j≠splitJoin i k)
    i j k hij hik hjk

private theorem splitJoin_inverse (j : Fin 4) (c : Fin 3) :
    ∃ i : Fin 4, i≠j ∧ splitJoin i j=c :=
  (by decide : ∀ j : Fin 4, ∀ c : Fin 3, ∃ i : Fin 4, i≠j ∧ splitJoin i j=c) j c

private theorem split_complement {i l : Fin 4} (hil : i≠l) :
    ∃ j k : Fin 4, j≠k ∧ j≠i ∧ j≠l ∧ k≠i ∧ k≠l ∧
      ∀ q : Fin 4, q=i ∨ q=l ∨ q=j ∨ q=k :=
  (by decide : ∀ i l : Fin 4, i≠l → ∃ j k : Fin 4,
    j≠k ∧ j≠i ∧ j≠l ∧ k≠i ∧ k≠l ∧ ∀ q : Fin 4, q=i ∨ q=l ∨ q=j ∨ q=k) i l hil

private theorem sum_complement (a : Fin 4 → ℕ) {i l j k : Fin 4}
    (hil : i≠l) (hjk : j≠k) (hji : j≠i) (hjl : j≠l) (hki : k≠i) (hkl : k≠l)
    (hcov : ∀ q : Fin 4, q=i ∨ q=l ∨ q=j ∨ q=k) :
    (∑ q, a q)=a i+a l+a j+a k := by
  have he : (univ : Finset (Fin 4))={i,l,j,k} := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact hcov x
  rw [he,sum_insert (by simp [hil,hji.symm,hki.symm]),
    sum_insert (by simp [hjl.symm,hkl.symm]),sum_pair hjk]
  omega

private theorem splitCredit_pair (v : Fin 4→Fin 4→ℕ) {i l j k : Fin 4}
    (hil : i≠l) (hjk : j≠k) (hji : j≠i) (hjl : j≠l) (hki : k≠i) (hkl : k≠l)
    (hcov : ∀ q : Fin 4, q=i ∨ q=l ∨ q=j ∨ q=k) :
    splitCredit v i l=v i j+v i k := by
  rw [splitCredit,sum_complement _ hil hjk hji hjl hki hkl hcov]
  simp [hji,hjl,hki,hkl]

section ActualSplit
variable {V : Type*} [Fintype V] [DecidableEq V]

private def creditEdges (G : ColourGraph V) (σ : Equiv.Perm (Fin 3))
    (M : Fin 4→Finset (V×V)) (i j : Fin 4) : Finset (V×V) :=
  (M j).filter fun e => G.adj (σ (splitJoin i j)) e.1 e.2

omit [Fintype V] in
private theorem credit_partition (G : ColourGraph V) (σ : Equiv.Perm (Fin 3))
    (M : Fin 4→Finset (V×V)) (hm : ∀ j, IsMatching (fun x y => G.colour x y≠none) (M j))
    (j : Fin 4) :
    (∑ i : Fin 4, if i=j then 0 else (creditEdges G σ M i j).card) = (M j).card := by
  let f (i : Fin 4) (x : V×V) := if i≠j ∧ G.adj (σ (splitJoin i j)) x.1 x.2 then 1 else (0:ℕ)
  have eq (i : Fin 4) :
      (if i=j then 0 else (creditEdges G σ M i j).card)=∑ x ∈ M j, f i x := by
    by_cases h : i=j
    · simp [f,h]
    · rw [ite_eq_right h,creditEdges,card_eq_sum_ones,sum_filter]
      simp [f,h]
  simp_rw [eq]
  rw [sum_comm,card_eq_sum_ones]
  apply sum_congr rfl
  intro x hx
  cases h : G.colour x.1 x.2 with
  | none => exact ((hm j).1 x hx).1.elim h
  | some c =>
    obtain ⟨i,hi,hcol⟩ := splitJoin_inverse j (σ.symm c)
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [f,hi,ColourGraph.adj,hcol,h]
    · intro k _ hki
      have hnot : ¬(k≠j ∧ G.adj (σ (splitJoin k j)) x.1 x.2) := by
        rintro ⟨hkj,hk⟩
        have hr : c=σ (splitJoin k j) := Option.some.inj (h.symm.trans hk)
        have hjk : splitJoin j i=splitJoin j k :=
          (splitJoin_symm _ _).trans (hcol.trans
            ((σ.injective ((σ.apply_symm_apply c).trans hr)).trans (splitJoin_symm _ _)))
        exact splitJoin_distinct j i k hi.symm hkj.symm hki.symm hjk
      exact ite_eq_right hnot

omit [Fintype V] in
private theorem SplitParts.card_parts {G : ColourGraph V} {S : Finset V}
    {σ : Equiv.Perm (Fin 3)} (P : SplitParts G S σ) :
    (∑ i, (P.part i).card)=S.card := by
  have he : (univ : Finset (Fin 4)).biUnion P.part=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,-,hi⟩ := mem_biUnion.mp hx
      exact P.inside i hi
    · intro hx
      obtain ⟨i,hi⟩ := P.cover x hx
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hd : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint P.part :=
    fun _ _ _ _ h => P.disjoint _ _ h
  rw [← card_biUnion hd,he]

private theorem split_known_join_nonbipartite (G : ColourGraph V) {b : ℕ}
    (hb : G.HasMissingBound b) {S : Finset V} {σ : Equiv.Perm (Fin 3)}
    (P : SplitParts G S σ) {i j : Fin 4} (hij : i≠j) (hj : 2*b+2<(P.part i).card)
    (C : ColourComponent V) (hc : C.c=σ (splitJoin i j))
    (hcall : ∀ x∈P.part i∪P.part j, x∈C.carrier G)
    {x y : V} (hx : x∈P.part j) (hy : y∈P.part j)
    (hxy : G.adj (σ (splitJoin i j)) x y) : ¬Bipartite (C.rel G) := by
  obtain ⟨z,hz,hxz,hyz⟩ := exists_common_present G hb x y (P.part i) hj
  rintro ⟨p,hp⟩
  have h₁ := hp (show C.rel G x y from ⟨hcall x (mem_union_right _ hx),hc.symm ▸ hxy⟩)
  have h₂ := hp (show C.rel G z x from ⟨hcall z (mem_union_left _ hz),hc.symm ▸
    P.join i j hij z hz x hx (by rwa [G.symm])⟩)
  have h₃ := hp (show C.rel G z y from ⟨hcall z (mem_union_left _ hz),hc.symm ▸
    P.join i j hij z hz y hy (by rwa [G.symm])⟩)
  have hn (a b c : Bool) (ha : a≠b) (hb : c≠a) (hc : c≠b) : False := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact hn _ _ _ h₁ h₂ h₃

/-- The split pattern, when all four parts are large enough for their joins and
each part has at most one third of the vertices, has the required eligible
matching with a uniform additive error. -/
theorem small_split_eligible_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    {S : Finset V} {σ : Equiv.Perm (Fin 3)} (P : SplitParts G S σ)
    (hlarge : ∀ i : Fin 4, 2*b+2<(P.part i).card)
    (hsmall : ∀ i : Fin 4, 3*(P.part i).card≤S.card) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤3*M.card+15*b+14 := by
  classical
  let E₀ (x y : V) := G.colour x y≠none
  have hex (i : Fin 4) : ∃ M : Finset (V×V), IsMatching E₀ M ∧ used M⊆P.part i ∧
      (P.part i).card≤2*M.card+b+1 :=
    dense_clique_matching G hb E₀ (P.part i) (fun _ _ _ _ _ h => h)
  choose M hm hu hMsize using hex
  let v (i j : Fin 4) := (creditEdges G σ M i j).card
  let a (i : Fin 4) := (P.part i).card
  have ha : (∑ i, a i)=S.card := P.card_parts
  have hVs : (∑ i : Fin 4, ∑ j : Fin 4, if i=j then 0 else v i j) = ∑ j, (M j).card := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => credit_partition G σ M hm j
  have hV : S.card≤2*(∑ i : Fin 4, ∑ j : Fin 4, if i=j then 0 else v i j)+4*b+4 := by
    rw [hVs]
    have h := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hMsize i)
    change (∑ i, a i)≤∑ i, (2*(M i).card+b+1) at h
    rw [ha,sum_add_distrib,sum_add_distrib,← mul_sum] at h
    simp [sum_const] at h
    omega
  have hp : ∃ i j : Fin 4, i≠j ∧ 0<v i j := by
    let j : Fin 4 := 0
    have hsz := hMsize j
    have hlj := hlarge j
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<(M j).card)
    have he' : G.colour e.1 e.2≠none := (hm j).1 e he |>.1
    cases hc : G.colour e.1 e.2 with
    | none => exact (he' hc).elim
    | some c =>
      obtain ⟨i,hi,hic⟩ := splitJoin_inverse j (σ.symm c)
      have hp : e∈creditEdges G σ M i j := by
        exact mem_filter.mpr ⟨he,by simpa [ColourGraph.adj,hic] using hc⟩
      exact ⟨i,j,hi,card_pos.mpr ⟨e,hp⟩⟩
  obtain ⟨i,l,hil,hcr,hsc⟩ := small_split_score a v S.card b ha hsmall hV hp
  obtain ⟨j,k,hjk,hji,hjl,hki,hkl,hcov⟩ := split_complement hil
  have hc2 := splitCredit_pair v hil hjk hji hjl hki hkl hcov
  rw [hc2] at hcr
  rw [splitScore,ite_eq_right hil,hc2] at hsc
  obtain ⟨C,hC,hCcover⟩ := dense_join_component G hb _ _ _ (hlarge i) (hlarge j) (P.join i j hji.symm)
  obtain ⟨D,hD,hDcover⟩ := dense_join_component G hb _ _ _ (hlarge i) (hlarge k) (P.join i k hki.symm)
  have hCD : C.c≠D.c := by
    rw [hC,hD]
    exact fun h => splitJoin_distinct i j k hji.symm hki.symm hjk (σ.injective h)
  obtain ⟨w,hw⟩ := card_pos.mp (by have := hlarge i; omega : 0<(P.part i).card)
  have hinter : (C.carrier G∩D.carrier G).Nonempty := ⟨w,
    hCcover w (mem_union_left _ hw),hDcover w (mem_union_left _ hw)⟩
  let J := creditEdges G σ M i j
  let K := creditEdges G σ M i k
  have hJ (e : V×V) (he : e∈J) : C.rel G e.1 e.2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact ⟨hCcover _ (mem_union_right _ (hu j (left_mem_used h₁))),hC.symm ▸ h₂⟩
  have hK (e : V×V) (he : e∈K) : D.rel G e.1 e.2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact ⟨hDcover _ (mem_union_right _ (hu k (left_mem_used h₁))),hD.symm ▸ h₂⟩
  have hel : EligiblePair G C D := by
    by_cases hp : 0<J.card
    · obtain ⟨e,he⟩ := card_pos.mp hp
      have hmem := (mem_filter.mp he).1
      exact eligible_of_nonbipartite_left (Or.inl hCD) hinter
        (split_known_join_nonbipartite G hb P hji.symm (hlarge i) C hC hCcover
          (hu j (left_mem_used hmem)) (hu j (right_mem_used hmem)) (mem_filter.mp he).2)
    · have hh : 0<K.card := by change 0<J.card+K.card at hcr; omega
      obtain ⟨e,he⟩ := card_pos.mp hh
      have hmem := (mem_filter.mp he).1
      exact eligible_of_nonbipartite_right (Or.inl hCD) hinter
        (split_known_join_nonbipartite G hb P hki.symm (hlarge i) D hD hDcover
          (hu k (left_mem_used hmem)) (hu k (right_mem_used hmem)) (mem_filter.mp he).2)
  have hJM : IsMatching (C.rel G) J :=
    ⟨fun e he => ⟨hJ e he,((hm j).1 _ (mem_filter.mp he).1).2⟩,
      ((hm j).subset (filter_subset _ _)).2⟩
  have hKM : IsMatching (D.rel G) K :=
    ⟨fun e he => ⟨hK e he,((hm k).1 _ (mem_filter.mp he).1).2⟩,
      ((hm k).subset (filter_subset _ _)).2⟩
  have hJsub : used J⊆P.part j := (used_mono (filter_subset _ _)).trans (hu j)
  have hKsub : used K⊆P.part k := (used_mono (filter_subset _ _)).trans (hu k)
  obtain ⟨hJK,hJKc⟩ := hJM.union_components hKM ((P.disjoint j k hjk).mono hJsub hKsub)
  let X := P.part j∪P.part k
  let Y := P.part i
  have hd : Disjoint X Y := disjoint_union_left.mpr
    ⟨P.disjoint j i hji,P.disjoint k i hki⟩
  have hjoin (x : V) (hx : x∈X) (y : V) (hy : y∈Y) (hv : G.colour x y≠none) :
      componentUnion G C D x y := by
    have hv' : G.colour y x≠none := by rwa [G.symm]
    rcases mem_union.mp hx with hj | hk
    · exact Or.inl ⟨hCcover x (mem_union_right _ hj),
        hC.symm ▸ G.adj_symm (P.join i j hji.symm y hy x hj hv')⟩
    · exact Or.inr ⟨hDcover x (mem_union_right _ hk),
        hD.symm ▸ G.adj_symm (P.join i k hki.symm y hy x hk hv')⟩
  let t := (S.card-12*b-12)/3
  have hsum : a i+a l+a j+a k=S.card := (sum_complement a hil hjk hji hjl hki hkl hcov).symm.trans ha
  have hX : X.card=a j+a k := card_union_of_disjoint (P.disjoint j k hjk)
  have htX : t≤X.card := by
    have hs₁ : 3*a i≤S.card := hsmall i
    have hs₂ : 3*a l≤S.card := hsmall l
    dsimp only [t]
    omega
  have htXY : 2*t≤X.card+Y.card := by
    have hs : 3*a l≤S.card := hsmall l
    change 2*t≤X.card+a i
    dsimp only [t]
    omega
  have htR : t≤(J∪K).card+Y.card := by
    have hs : S.card≤3*(a i+J.card+K.card)+12*b+12 := by
      change S.card≤3*(a i+(J.card+K.card))+12*b+12 at hsc
      omega
    change t≤(J∪K).card+a i
    dsimp only [t]
    omega
  have hJKX : used (J∪K)⊆X := used_union J K ▸ union_subset_union hJsub hKsub
  obtain ⟨N,hN,hNY,hNt⟩ := reserve_join_matching G hb _ X Y hd hjoin (J∪K) hJK hJKX
    t htX htXY htR
  refine ⟨C,D,N,hel,hN,hNY.trans (union_subset (union_subset (P.inside j) (P.inside k))
    (P.inside i)),?_⟩
  dsimp only [t] at hNt
  omega

#print axioms small_split_eligible_matching
end ActualSplit


private theorem three_pair_scores (a b₁ b₂ b₃ p₁ p₂ p₃ n b : ℕ)
    (hs : a+b₁+b₂+b₃=n) (hM : a≤2*(p₁+p₂+p₃)+b+1) (hp : 0<p₁+p₂+p₃) :
    (0<p₁+p₂ ∧ n≤3*(p₁+p₂+b₁+b₂)+b+1) ∨
    (0<p₁+p₃ ∧ n≤3*(p₁+p₃+b₁+b₃)+b+1) ∨
    (0<p₂+p₃ ∧ n≤3*(p₂+p₃+b₂+b₃)+b+1) := by
  omega

section LargeSplit
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem split_pair_reserve (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    {S : Finset V} {σ : Equiv.Perm (Fin 3)} (P : SplitParts G S σ)
    (hlarge : ∀ i : Fin 4, 2*b+2<(P.part i).card)
    {i j k : Fin 4} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (M : Finset (V×V)) (hM : IsMatching (fun x y => G.colour x y≠none) M)
    (hU : used M⊆P.part i) (t : ℕ) (htI : t≤(P.part i).card)
    (htS : 2*t≤(P.part i).card+(P.part j).card+(P.part k).card)
    (hcredit : let J := creditEdges G σ (fun _ => M) j i
               let K := creditEdges G σ (fun _ => M) k i
               0<J.card+K.card ∧
                 t≤J.card+K.card+(P.part j).card+(P.part k).card) :
    ∃ (C D : ColourComponent V) (N : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) N ∧ used N⊆S ∧ t≤N.card+b := by
  let J := creditEdges G σ (fun _ => M) j i
  let K := creditEdges G σ (fun _ => M) k i
  change 0<J.card+K.card ∧ t≤J.card+K.card+(P.part j).card+(P.part k).card at hcredit
  obtain ⟨C,hC,hCJ⟩ := dense_join_component G hb _ _ _ (hlarge i) (hlarge j) (P.join i j hij)
  obtain ⟨D,hD,hDK⟩ := dense_join_component G hb _ _ _ (hlarge i) (hlarge k) (P.join i k hik)
  have hne : C.c≠D.c := by
    rw [hC,hD]
    exact fun h => splitJoin_distinct i j k hij hik hjk (σ.injective h)
  have hj (x : V×V) (hx : x∈J) : C.rel G x.1 x.2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hr : splitJoin j i=splitJoin i j := splitJoin_symm j i
    rw [hr] at h₂
    exact ⟨hCJ _ (mem_union_left _ (hU (left_mem_used h₁))),hC.symm ▸ h₂⟩
  have hk (x : V×V) (hx : x∈K) : D.rel G x.1 x.2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hr : splitJoin k i=splitJoin i k := splitJoin_symm k i
    rw [hr] at h₂
    exact ⟨hDK _ (mem_union_left _ (hU (left_mem_used h₁))),hD.symm ▸ h₂⟩
  obtain ⟨x,hx⟩ := card_pos.mp (by have := hlarge i; omega : 0<(P.part i).card)
  have hint : (C.carrier G ∩ D.carrier G).Nonempty := ⟨x,
    hCJ _ (mem_union_left _ hx),hDK _ (mem_union_left _ hx)⟩
  have hel : EligiblePair G C D := by
    by_cases hJ : 0<J.card
    · obtain ⟨e,he⟩ := card_pos.mp hJ
      have hmem : e∈M := (mem_filter.mp he).1
      have hci : C.c=σ (splitJoin j i) := by rw [splitJoin_symm j i]; exact hC
      have hcover : ∀ w∈P.part j∪P.part i, w∈C.carrier G := by
        rw [union_comm]
        exact hCJ
      exact eligible_of_nonbipartite_left (Or.inl hne) hint
        (split_known_join_nonbipartite G hb P hij.symm (hlarge j) C hci hcover
          (hU (left_mem_used hmem)) (hU (right_mem_used hmem)) (mem_filter.mp he).2)
    · obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<K.card)
      have hmem : e∈M := (mem_filter.mp he).1
      have hdi : D.c=σ (splitJoin k i) := by rw [splitJoin_symm k i]; exact hD
      have hcover : ∀ w∈P.part k∪P.part i, w∈D.carrier G := by
        rw [union_comm]
        exact hDK
      exact eligible_of_nonbipartite_right (Or.inl hne) hint
        (split_known_join_nonbipartite G hb P hik.symm (hlarge k) D hdi hcover
          (hU (left_mem_used hmem)) (hU (right_mem_used hmem)) (mem_filter.mp he).2)
  have hJsub : J⊆M := filter_subset _ _
  have hKsub : K⊆M := filter_subset _ _
  have hsub : J∪K⊆M := union_subset hJsub hKsub
  have hJK : IsMatching (componentUnion G C D) (J∪K) := by
    refine ⟨fun e he => ?_,(hM.subset hsub).2⟩
    refine ⟨?_,(hM.1 e (hsub he)).2⟩
    rcases mem_union.mp he with he | he
    · exact Or.inl (hj e he)
    · exact Or.inr (hk e he)
  have hdis : Disjoint J K := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    exact hne (Option.some.inj ((hj e h₁).2.symm.trans (hk e h₂).2))
  let A := P.part i
  let B := P.part j ∪ P.part k
  have hd : Disjoint A B := disjoint_union_right.mpr ⟨P.disjoint i j hij,P.disjoint i k hik⟩
  have hBc : B.card=(P.part j).card+(P.part k).card := card_union_of_disjoint (P.disjoint j k hjk)
  have hjoin (x : V) (hx : x∈A) (y : V) (hy : y∈B) (he : G.colour x y≠none) :
      componentUnion G C D x y := by
    rcases mem_union.mp hy with hy | hy
    · exact Or.inl ⟨hCJ x (mem_union_left _ hx),hC.symm ▸ P.join i j hij x hx y hy he⟩
    · exact Or.inr ⟨hDK x (mem_union_left _ hx),hD.symm ▸ P.join i k hik x hx y hy he⟩
  have htAB : 2*t≤A.card+B.card := by
    change 2*t ≤ (P.part i).card+B.card
    omega
  have htR : t≤(J∪K).card+B.card := by
    rw [card_union_of_disjoint hdis,hBc]
    omega
  obtain ⟨N,hN,hused,hNc⟩ := reserve_join_matching G hb _ A B hd hjoin (J∪K) hJK
    ((used_mono hsub).trans hU) t htI htAB htR
  exact ⟨C,D,N,hel,hN,hused.trans (union_subset (P.inside i)
    (union_subset (P.inside j) (P.inside k))),hNc⟩

/-- The large-part branch of the split pattern, with an integral error bound. -/
theorem large_split_eligible_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    {S : Finset V} {σ : Equiv.Perm (Fin 3)} (P : SplitParts G S σ)
    (hlarge : ∀ i : Fin 4, 2*b+2<(P.part i).card)
    (i : Fin 4) (hi : S.card≤3*(P.part i).card) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤3*M.card+4*b+3 := by
  let a (j : Fin 4) := (P.part j).card
  let t := (S.card-b-1)/3
  have htI : t≤a i := by dsimp only [t]; change S.card≤3*a i at hi; omega
  obtain ⟨M,hM,hU,hm⟩ := dense_clique_matching G hb (fun x y => G.colour x y≠none)
    (P.part i) (fun _ _ _ _ _ h => h)
  have hMpos : 0<M.card := by have h := hlarge i; omega
  let p (j : Fin 4) := (creditEdges G σ (fun _ => M) j i).card
  have hp : ∃ j : Fin 4, j≠i ∧ 0<p j := by
    obtain ⟨r,hr⟩ := card_pos.mp hMpos
    have hh := (hM.1 r hr).1
    cases he : G.colour r.1 r.2 with
    | none => exact (hh he).elim
    | some c =>
      obtain ⟨j,hji,hjc⟩ := splitJoin_inverse i (σ.symm c)
      have hmem : r∈creditEdges G σ (fun _ => M) j i :=
        mem_filter.mpr ⟨hr,by simpa [ColourGraph.adj,hjc] using he⟩
      exact ⟨j,hji,card_pos.mpr ⟨r,hmem⟩⟩
  have build (j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
      (hpos : 0<p j+p k) (hsc : t≤p j+p k+a j+a k) (hts : 2*t≤a i+a j+a k) :
      ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
        IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤3*M.card+4*b+3 := by
    obtain ⟨C,D,N,he,hN,hused,hNc⟩ := split_pair_reserve G hb P hlarge hij hik hjk M hM hU
      t htI hts ⟨hpos,hsc⟩
    refine ⟨C,D,N,he,hN,hused,?_⟩
    dsimp only [t] at hNc
    omega
  by_cases hbig : ∃ j : Fin 4, j≠i ∧ t≤a j
  · obtain ⟨j,hji,hj⟩ := hbig
    obtain ⟨k,hki,hk⟩ := hp
    by_cases hkj : k=j
    · obtain ⟨l,hlj,hli⟩ :=
        (by decide : ∀ j i : Fin 4, ∃ l : Fin 4, l≠j ∧ l≠i) j i
      rw [hkj] at hk
      exact build j l hji.symm hli.symm hlj.symm (by omega) (by omega) (by omega)
    · exact build j k hji.symm hki.symm (Ne.symm hkj) (by omega) (by omega) (by omega)
  · obtain ⟨l,hil⟩ := (by decide : ∀ i : Fin 4, ∃ l : Fin 4, i≠l) i
    obtain ⟨j,k,hjk,hji,hjl,hki,hkl,hcov⟩ := split_complement hil
    have hA : a i+a l+a j+a k=S.card :=
      (sum_complement a hil hjk hji hjl hki hkl hcov).symm.trans P.card_parts
    have hpc := credit_partition G σ (fun _ => M) (fun _ => hM) i
    change (∑ q : Fin 4, if q=i then 0 else p q)=M.card at hpc
    rw [sum_complement _ hil hjk hji hjl hki hkl hcov] at hpc
    simp [hil.symm,hji,hki] at hpc
    have hs₁ : a j<t := Nat.lt_of_not_ge (fun h => hbig ⟨j,hji,h⟩)
    have hs₂ : a k<t := Nat.lt_of_not_ge (fun h => hbig ⟨k,hki,h⟩)
    have hs₃ : a l<t := Nat.lt_of_not_ge (fun h => hbig ⟨l,hil.symm,h⟩)
    change a i≤2*M.card+b+1 at hm
    rcases three_pair_scores (a i) (a j) (a k) (a l) (p j) (p k) (p l) S.card b
      (by omega) (by omega) (by omega) with h | h | h
    · exact build j k hji.symm hki.symm hjk h.1 (by dsimp only [t]; omega)
        (by dsimp only [t]; omega)
    · exact build j l hji.symm hil hjl h.1 (by dsimp only [t]; omega)
        (by dsimp only [t]; omega)
    · exact build k l hki.symm hil hkl h.1 (by dsimp only [t]; omega)
        (by dsimp only [t]; omega)

/-- The complete split case whenever each part is large enough for its joins. -/
theorem split_eligible_matching (G : ColourGraph V) {b : ℕ} (hb : G.HasMissingBound b)
    {S : Finset V} {σ : Equiv.Perm (Fin 3)} (P : SplitParts G S σ)
    (hlarge : ∀ i : Fin 4, 2*b+2<(P.part i).card) :
    ∃ (C D : ColourComponent V) (M : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) M ∧ used M⊆S ∧ S.card≤3*M.card+15*b+14 := by
  by_cases h : ∀ i : Fin 4, 3*(P.part i).card≤S.card
  · exact small_split_eligible_matching G hb P hlarge h
  · obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨C,D,M,hC,hM,hU,hsize⟩ := large_split_eligible_matching G hb P hlarge i (by omega)
    exact ⟨C,D,M,hC,hM,hU,by omega⟩

#print axioms split_eligible_matching
end LargeSplit

#print axioms small_split_score
end KiwiLean.Wave9_6
