import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Exact finite rank counts for nested sets with successive distinguished
maxima. This supplies the product in a fixed center-order sector. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev RankOrder (V : Type) [Fintype V] := V ≃ Fin (Fintype.card V)

def rankMaximum (s : Finset V) (x : V) (e : RankOrder V) : Prop :=
  ∀ y ∈ s, e y ≤ e x

def rearrangeRanks (e : RankOrder V) (x y : V) : RankOrder V :=
  (Equiv.swap x y).trans e

private theorem rearrange_involutive (e : RankOrder V) (x y : V) :
    rearrangeRanks (rearrangeRanks e x y) x y = e := by
  ext z
  simp [rearrangeRanks]

omit [Fintype V] in
private theorem swap_mem {s : Finset V} {x y z : V}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) : Equiv.swap x y z ∈ s := by
  by_cases hzx : z=x
  · subst z
    simpa using hy
  · by_cases hzy : z=y
    · subst z
      simpa using hx
    · simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz

private theorem rankMaximum_move {s : Finset V} {x y : V} {e : RankOrder V}
    (hx : x ∈ s) (hy : y ∈ s) (h : rankMaximum s x e) :
    rankMaximum s y (rearrangeRanks e x y) := by
  intro z hz
  change e (Equiv.swap x y z) ≤ e (Equiv.swap x y y)
  rw [Equiv.swap_apply_right]
  exact h _ (swap_mem hx hy hz)

omit [DecidableEq V] in
private theorem rankMaximum_unique {s : Finset V} {x y : V} {e : RankOrder V}
    (hx : x ∈ s) (hy : y ∈ s) (h₁ : rankMaximum s x e) (h₂ : rankMaximum s y e) :
    x = y := e.injective (le_antisymm (h₂ x hx) (h₁ y hy))

/-- If a constraint is invariant under relabeling points of a set, fixing its
largest point divides the number of admissible ambient rankings by the set size. -/
theorem rankMaximum_factor {s : Finset V} {x : V} (hx : x ∈ s)
    (P : RankOrder V → Prop)
    (hP : ∀ e y, y ∈ s → P e → P (rearrangeRanks e x y)) :
    s.card * Nat.card {e : RankOrder V // rankMaximum s x e ∧ P e} =
      Nat.card {e : RankOrder V // P e} := by
  classical
  let L := {e : RankOrder V // rankMaximum s x e ∧ P e}
  let R := {e : RankOrder V // P e}
  let f (z : Prod (↥s) L) : R :=
    ⟨rearrangeRanks z.2.val x z.1.val,hP _ _ z.1.property z.2.property.2⟩
  have hf : Function.Injective f := by
    rintro ⟨a,e⟩ ⟨b,g⟩ h
    have H : rearrangeRanks e.val x a.val = rearrangeRanks g.val x b.val := congrArg Subtype.val h
    have ha := rankMaximum_move hx a.property e.property.1
    have hb := rankMaximum_move hx b.property g.property.1
    rw [H] at ha
    have heq : a=b := Subtype.ext (rankMaximum_unique a.property b.property ha hb)
    subst b
    have HH := congrArg (fun q ↦ rearrangeRanks q x a.val) H
    rw [rearrange_involutive,rearrange_involutive] at HH
    exact Prod.ext rfl (Subtype.ext HH)
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image s w.val ⟨x,hx⟩
    have hp : P (rearrangeRanks w.val x y) := hP _ _ hy w.property
    have hymax : rankMaximum s y w.val := hmax
    have hmax' : rankMaximum s x (rearrangeRanks w.val x y) := by
      have H := rankMaximum_move hy hx hymax
      simpa [rearrangeRanks,Equiv.swap_comm y x] using H
    refine ⟨(⟨y,hy⟩,⟨_,hmax',hp⟩),Subtype.ext ?_⟩
    exact rearrange_involutive w.val x y
  have H := Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := (s : Type)),Fintype.card_coe] at H

def sectorRanks (L : List (Finset V × V)) :=
  {e : RankOrder V // ∀ q ∈ L, rankMaximum q.1 q.2 e}

/-- In a sequence of nested sets, with each later pivot new, the exact
count of orders with prescribed maxima is the ambient factorial divided
by the product of the set sizes (stated without division). -/
theorem nested_rankMaxima_count (L : List (Finset V × V))
    (hmem : ∀ q ∈ L, q.2 ∈ q.1)
    (hchain : L.Pairwise (fun a b ↦ a.1 ⊆ b.1 ∧ b.2 ∉ a.1)) :
    (L.map (fun q ↦ q.1.card)).prod * Nat.card (sectorRanks L) =
      (Fintype.card V).factorial := by
  classical
  induction L with
  | nil =>
    let e : sectorRanks ([] : List (Finset V × V)) ≃ RankOrder V :=
      { toFun := Subtype.val, invFun := fun q ↦ ⟨q,by simp⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    simp only [List.map_nil,List.prod_nil,one_mul,Nat.card_congr e,Nat.card_eq_fintype_card]
    exact Fintype.card_equiv (Fintype.equivFin V)
  | cons a L ih =>
    obtain ⟨hall,hrest⟩ := List.pairwise_cons.mp hchain
    have hmem' : ∀ q ∈ L, q.2 ∈ q.1 :=
      fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq)
    let P (e : RankOrder V) := ∀ q ∈ L, rankMaximum q.1 q.2 e
    have hP (e : RankOrder V) (y : V) (hy : y ∈ a.1) (he : P e) :
        P (rearrangeRanks e a.2 y) := by
      intro q hq z hz
      obtain ⟨hsub,hnew⟩ := hall q hq
      have ha2 : a.2 ∈ a.1 := hmem a (by simp)
      have ha' : q.2 ≠ a.2 := fun hh ↦ hnew (hh ▸ ha2)
      have hy' : q.2 ≠ y := fun hh ↦ hnew (hh ▸ hy)
      change e (Equiv.swap a.2 y z) ≤ e (Equiv.swap a.2 y q.2)
      rw [Equiv.swap_apply_of_ne_of_ne ha' hy']
      by_cases hz' : z ∈ a.1
      · exact he q hq _ (hsub (swap_mem ha2 hy hz'))
      · have hz1 : z ≠ a.2 := fun h ↦ hz' (h ▸ ha2)
        have hz2 : z ≠ y := fun h ↦ hz' (h ▸ hy)
        rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
        exact he q hq z hz
    have H := rankMaximum_factor (hmem a (by simp)) P hP
    let eqv : sectorRanks (a::L) ≃ {e : RankOrder V // rankMaximum a.1 a.2 e ∧ P e} :=
      { toFun := fun e ↦ ⟨e.val,e.property a (by simp),
          fun q hq ↦ e.property q (List.mem_cons_of_mem _ hq)⟩
        invFun := fun e ↦ ⟨e.val,by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact e.property.1
          · exact e.property.2 q hq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [List.map_cons,List.prod_cons,mul_right_comm,Nat.card_congr eqv,H]
    rw [mul_comm]
    exact ih hmem' hrest

#print axioms nested_rankMaxima_count

section TwoLayer
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/- Add one center and its neighbors to the running set. -/
private def addCenter (N : A → Finset B) (S : Finset (A ⊕ B)) (a : A) :=
  S ∪ insert (.inl a) ((N a).map Function.Embedding.inr)

/-- For each center in the prescribed order, record its prefix of centers and
the union of the neighborhoods of that prefix. -/
def centerPrefixes (N : A → Finset B) (S : Finset (A ⊕ B)) :
    List A → List (Finset (A ⊕ B) × (A ⊕ B))
  | [] => []
  | a::L => let T := addCenter N S a; (T,.inl a)::centerPrefixes N T L

omit [Fintype A] [Fintype B] in
private theorem mem_addCenter_inl (N : A → Finset B) (S : Finset (A ⊕ B)) (a z : A) :
    Sum.inl z ∈ addCenter N S a ↔ Sum.inl z ∈ S ∨ z=a := by
  simp [addCenter,Finset.mem_map,or_comm]

omit [Fintype A] [Fintype B] in
private theorem mem_addCenter_inr (N : A → Finset B) (S : Finset (A ⊕ B)) (a : A) (z : B) :
    Sum.inr z ∈ addCenter N S a ↔ Sum.inr z ∈ S ∨ z ∈ N a := by
  simp [addCenter]

omit [Fintype A] [Fintype B] in
private theorem subset_addCenter (N : A → Finset B) (S : Finset (A ⊕ B)) (a : A) :
    S ⊆ addCenter N S a := Finset.subset_union_left

omit [Fintype A] [Fintype B] in
private theorem prefix_pivot (N : A → Finset B) (L : List A) :
    ∀ (S : Finset (A ⊕ B)) q, q ∈ centerPrefixes N S L →
      S ⊆ q.1 ∧ q.2 ∈ q.1 ∧ ∃ a ∈ L, q.2 = Sum.inl a := by
  induction L with
  | nil => simp [centerPrefixes]
  | cons a L ih =>
    intro S q hq
    rw [centerPrefixes,List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨subset_addCenter N S a,(mem_addCenter_inl N S a a).mpr (Or.inr rfl),
        a,by simp,rfl⟩
    · obtain ⟨hsub,hmem,z,hz,he⟩ := ih _ _ hq
      exact ⟨(subset_addCenter N S a).trans hsub,hmem,z,List.mem_cons_of_mem _ hz,he⟩

omit [Fintype A] [Fintype B] in
private theorem prefixes_pairwise (N : A → Finset B) (L : List A) (hL : L.Nodup) :
    ∀ S : Finset (A ⊕ B), (∀ a ∈ L, Sum.inl a ∉ S) →
      (centerPrefixes N S L).Pairwise (fun a b ↦ a.1 ⊆ b.1 ∧ b.2 ∉ a.1) := by
  induction L with
  | nil => simp [centerPrefixes]
  | cons a L ih =>
    intro S hS
    obtain ⟨haf,hn⟩ := List.nodup_cons.mp hL
    have H (z : A) (hz : z ∈ L) : Sum.inl z ∉ addCenter N S a := by
      rw [mem_addCenter_inl]
      exact fun he ↦ he.elim (hS z (List.mem_cons_of_mem _ hz))
        (fun h ↦ haf (h ▸ hz))
    rw [centerPrefixes,List.pairwise_cons]
    refine ⟨?_,ih hn _ H⟩
    intro q hq
    obtain ⟨hsub,_,z,hz,hzq⟩ := prefix_pivot N L _ _ hq
    exact ⟨hsub,hzq.symm ▸ H z hz⟩

private theorem prefixes_conditions (N : A → Finset B) (L : List A) (hL : L.Nodup)
    (e : RankOrder (A ⊕ B)) :
    ∀ S : Finset (A ⊕ B), (∀ q ∈ centerPrefixes N S L, rankMaximum q.1 q.2 e) ↔
      (∀ a ∈ L, ∀ z ∈ S, e z ≤ e (.inl a)) ∧
        L.Pairwise (fun a b ↦ e (.inl a) < e (.inl b)) ∧
        (∀ a ∈ L, ∀ z ∈ N a, e (.inr z) ≤ e (.inl a)) := by
  induction L with
  | nil => simp [centerPrefixes]
  | cons a L ih =>
    intro S
    obtain ⟨haf,hn⟩ := List.nodup_cons.mp hL
    let T := addCenter N S a
    change (∀ q ∈ (T,.inl a)::centerPrefixes N T L, _) ↔ _
    rw [List.forall_mem_cons,ih hn T,List.pairwise_cons]
    constructor
    · rintro ⟨ha,hS,hp,hN⟩
      refine ⟨?_,⟨?_,hp⟩,?_⟩
      · intro b hb z hz
        rcases List.mem_cons.mp hb with he | hb
        · subst b
          exact ha z (subset_addCenter N S a hz)
        · exact hS b hb z (subset_addCenter N S a hz)
      · intro b hb
        apply lt_of_le_of_ne (hS b hb _ ((mem_addCenter_inl N S a a).mpr (Or.inr rfl)))
        exact fun hh ↦ haf (Sum.inl.inj (e.injective hh) ▸ hb)
      · intro b hb z hz
        rcases List.mem_cons.mp hb with he | hb
        · subst b
          exact ha _ ((mem_addCenter_inr N S a z).mpr (Or.inr hz))
        · exact hN b hb z hz
    · rintro ⟨hS,⟨hab,hp⟩,hN⟩
      have hA : rankMaximum T (.inl a) e := by
        rintro (z | z) hz
        · rcases (mem_addCenter_inl N S a z).mp hz with hz | rfl
          · exact hS a (by simp) _ hz
          · exact le_rfl
        · rcases (mem_addCenter_inr N S a z).mp hz with hz | hz
          · exact hS a (by simp) _ hz
          · exact hN a (by simp) z hz
      refine ⟨hA,?_,hp,fun b hb ↦ hN b (List.mem_cons_of_mem _ hb)⟩
      intro b hb z hz
      exact (hA z hz).trans (hab b hb).le

/-- Ranks in the sector specified by a fixed distinct list of centers:
centers appear in that order, and each incident leaf precedes its center. -/
def centerSector (N : A → Finset B) (L : List A) :=
  {e : RankOrder (A ⊕ B) // L.Pairwise (fun a b ↦ e (.inl a) < e (.inl b)) ∧
    ∀ a ∈ L, ∀ z ∈ N a, e (.inr z) ≤ e (.inl a)}

/-- Exact extension count in a prescribed center-order sector, valid even
without nested neighborhoods. In a nested family each prefix set size is the
prefix length plus the largest incident degree. -/
theorem centerSector_count (N : A → Finset B) (L : List A) (hL : L.Nodup) :
    ((centerPrefixes N ∅ L).map (fun q ↦ q.1.card)).prod *
      Nat.card (centerSector N L) = (Fintype.card (A ⊕ B)).factorial := by
  classical
  have H := nested_rankMaxima_count (centerPrefixes N ∅ L)
    (fun q hq ↦ (prefix_pivot N L ∅ q hq).2.1)
    (prefixes_pairwise N L hL ∅ (by simp))
  have HH (e : RankOrder (A ⊕ B)) :
      (∀ q ∈ centerPrefixes N ∅ L, rankMaximum q.1 q.2 e) ↔
      L.Pairwise (fun a b ↦ e (.inl a) < e (.inl b)) ∧
        (∀ a ∈ L, ∀ z ∈ N a, e (.inr z) ≤ e (.inl a)) := by
    simpa using prefixes_conditions N L hL e ∅
  let eqv : sectorRanks (centerPrefixes N ∅ L) ≃ centerSector N L :=
    { toFun := fun e ↦ ⟨e.val,(HH e.val).mp e.property⟩
      invFun := fun e ↦ ⟨e.val,(HH e.val).mpr e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rwa [Nat.card_congr eqv] at H

#print axioms centerSector_count

omit [Fintype A] [Fintype B] [DecidableEq A] in
private theorem nestedUnion_card (N : A → Finset B) (s : Finset A)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a) :
    (s.biUnion N).card = s.sup (fun a ↦ (N a).card) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (fun a ↦ (N a).card) hs
    have H (a : A) (ha : a ∈ s) : N a ⊆ N m := by
      rcases hn a m with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmax _ ha)).symm.subset
    have hUnion : s.biUnion N = N m := by
      apply Finset.Subset.antisymm
      · intro z hz
        obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
        exact H a ha hza
      · intro z hz
        exact Finset.mem_biUnion.mpr ⟨m,hm,hz⟩
    rw [hUnion]
    exact le_antisymm (Finset.le_sup (f := fun a ↦ (N a).card) hm) (Finset.sup_le hmax)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private def centerFootprint (N : A → Finset B) (M : List A) : Finset (A ⊕ B) :=
  M.toFinset.map Function.Embedding.inl ∪ (M.toFinset.biUnion N).map Function.Embedding.inr

omit [Fintype A] [Fintype B] in
private theorem addCenter_footprint (N : A → Finset B) (M : List A) (a : A) :
    addCenter N (centerFootprint N M) a = centerFootprint N (a::M) := by
  ext z
  cases z with
  | inl z => simp [mem_addCenter_inl,centerFootprint,Finset.mem_map,or_comm]
  | inr z => simp [mem_addCenter_inr,centerFootprint,Finset.mem_map,Finset.biUnion_insert,or_comm]

omit [Fintype A] [Fintype B] in
private theorem footprint_card (N : A → Finset B)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a) (M : List A) (hM : M.Nodup) :
    (centerFootprint N M).card = M.length + M.toFinset.sup (fun a ↦ (N a).card) := by
  have H : Disjoint (M.toFinset.map (Function.Embedding.inl : A ↪ A ⊕ B))
      ((M.toFinset.biUnion N).map Function.Embedding.inr) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h₁ h₂
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h₁
    simp [Finset.mem_map] at h₂
  rw [centerFootprint,Finset.card_union_of_disjoint H,Finset.card_map,Finset.card_map,
    List.toFinset_card_of_nodup hM,nestedUnion_card N _ hn]

/-- Prefix denominators indexed by an accumulated list of earlier centers. -/
def prefixDegreeSizes (N : A → Finset B) (M : List A) : List A → List ℕ
  | [] => []
  | a::L =>
    let T := a::M
    (T.length+T.toFinset.sup (fun a ↦ (N a).card))::prefixDegreeSizes N T L

omit [Fintype A] [Fintype B] in
private theorem prefix_sizes (N : A → Finset B) (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    (L : List A) : ∀ M : List A, (L.reverse ++ M).Nodup →
    (centerPrefixes N (centerFootprint N M) L).map (fun q ↦ q.1.card) =
      prefixDegreeSizes N M L := by
  induction L with
  | nil => simp [centerPrefixes,prefixDegreeSizes]
  | cons a L ih =>
    intro M h
    have H : (L.reverse ++ (a::M)).Nodup := by simpa [List.reverse_cons,List.append_assoc] using h
    have hT : (a::M).Nodup := H.sublist (List.sublist_append_right _ _)
    simp only [centerPrefixes,prefixDegreeSizes,List.map_cons,addCenter_footprint,
      footprint_card N hn (a::M) hT,ih _ H]

/-- Finite product sector formula with denominators equal to the prefix
length plus its maximal degree; no integrals or real-label limits. -/
theorem nested_centerSector_count (N : A → Finset B) (L : List A) (hL : L.Nodup)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a) :
    (prefixDegreeSizes N [] L).prod * Nat.card (centerSector N L) =
      (Fintype.card (A ⊕ B)).factorial := by
  have H := prefix_sizes N hn L [] (by simpa using hL)
  have he : centerFootprint N [] = ∅ := by simp [centerFootprint]
  rw [he] at H
  rw [← H]
  exact centerSector_count N L hL

#print axioms nested_centerSector_count
end TwoLayer
end
end KiwiLean.P6c
