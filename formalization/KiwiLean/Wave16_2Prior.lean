module

public import KiwiLean.Wave16_2Excluded

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic

/-! Direct invariants underlying the gcd and lower-triangle exclusions. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Perm
open scoped Sym2

private def relStab (n : ℕ) (r : Fin n → Fin n → Prop) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {p | ∀ x y, r (p x) (p y) ↔ r x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    rintro p q hp hq x y
    exact (hp _ _).trans (hq _ _)
  inv_mem' := by
    rintro p hp x y
    have h := hp (p⁻¹ x) (p⁻¹ y)
    simpa using h.symm

private theorem rev_mem_relStab {n s : ℕ} {r : Fin n → Fin n → Prop}
    (h : ∀ x y, r x y → r (rev n s x) (rev n s y)) : rev n s ∈ relStab n r := by
  intro x y
  refine ⟨fun hr => ?_, h x y⟩
  have hh := h (rev n s x) (rev n s y) hr
  simpa only [show ∀ z, rev n s (rev n s z) = z from (rev n s).left_inv] using hh

private theorem group_le_relStab {n m k : ℕ} {r : Fin n → Fin n → Prop}
    (hn : ∀ x y, r x y → r (rev n n x) (rev n n y))
    (hm : ∀ x y, r x y → r (rev n m x) (rev n m y))
    (hk : ∀ x y, r x y → r (rev n k x) (rev n k y)) :
    group n m k ≤ relStab n r := by
  rw [group, Subgroup.closure_le]
  simp [Set.insert_subset_iff, rev_mem_relStab hn, rev_mem_relStab hm, rev_mem_relStab hk]

private theorem mod_add_of_dvd {g a : ℕ} (h : g ∣ a) (b : ℕ) :
    (a+b)%g = b%g := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]

private def endpointResidue (n g : ℕ) (x : Fin n) : Prop :=
  x.val%g=0 ∨ (n-1-x.val)%g=0

private theorem rev_endpointResidue {n s g : ℕ} (hs : s ≤ n) (hd : g ∣ n-s)
    (x : Fin n) (hx : endpointResidue n g x) :
    endpointResidue n g (rev n s x) := by
  unfold endpointResidue
  rw [rev_val, min_eq_right hs]
  by_cases hxs : x.val < s
  · rw [ite_eq_left hxs]
    have h₁ : (s-1-x.val)%g = (n-1-x.val)%g := by
      rw [show n-1-x.val = (n-s)+(s-1-x.val) by omega, mod_add_of_dvd hd]
    have h₂ : (n-1-(s-1-x.val))%g = x.val%g := by
      rw [show n-1-(s-1-x.val) = (n-s)+x.val by omega, mod_add_of_dvd hd]
    rw [h₁,h₂]
    exact hx.elim Or.inr Or.inl
  · rwa [ite_eq_right hxs]

private theorem endpointResidue_exclusion {n m k g : ℕ} (hn : 0 < n)
    (hm : m ≤ n) (hk : k ≤ n) (hgm : g ∣ n-m) (hgk : g ∣ n-k)
    (v : Fin n) (hv : ¬ endpointResidue n g v) : group n m k ≠ ⊤ := by
  let u : Fin n := ⟨0,hn⟩
  have hu : endpointResidue n g u := Or.inl (Nat.zero_mod _)
  have hG : group n m k ≤ relStab n (fun x _ => endpointResidue n g x) :=
    group_le_relStab
      (fun x _ => rev_endpointResidue le_rfl (by simp) x)
      (fun x _ => rev_endpointResidue hm hgm x)
      (fun x _ => rev_endpointResidue hk hgk x)
  intro htop
  have hmem : swap u v ∈ group n m k := htop ▸ Subgroup.mem_top _
  have hp := (hG hmem : swap u v ∈ relStab n (fun x _ => endpointResidue n g x))
  exact hv (by simpa only [swap_apply_left] using (hp u u).mpr hu)

private theorem exists_not_endpointResidue {n g : ℕ} (hn : 3 ≤ n) (hg : 3 ≤ g) :
    ∃ v : Fin n, ¬ endpointResidue n g v := by
  let v₁ : Fin n := ⟨1,by omega⟩
  let v₂ : Fin n := ⟨2,by omega⟩
  have h₁ : ¬ v₁.val%g=0 := by
    change ¬ 1%g=0
    rw [Nat.mod_eq_of_lt (by omega : 1<g)]
    decide
  have h₂ : ¬ v₂.val%g=0 := by
    change ¬ 2%g=0
    rw [Nat.mod_eq_of_lt (by omega : 2<g)]
    decide
  by_cases h : endpointResidue n g v₁
  · refine ⟨v₂,fun hh => ?_⟩
    have H1 := h.resolve_left h₁
    have H2 := hh.resolve_left h₂
    have hEq : (n-1-v₁.val)%g = ((n-1-v₂.val)+1)%g := by
      congr 1
      dsimp only [v₁,v₂]
      omega
    rw [H1, Nat.add_mod, H2, Nat.mod_eq_of_lt (by omega : 1<g), zero_add,
      Nat.mod_eq_of_lt (by omega : 1<g)] at hEq
    omega
  · exact ⟨v₁,h⟩

private theorem rev_preserves_consecutive_pairs {n s : ℕ} (hs : s ≤ n) (he : s%2=0)
    (x y : Fin n) (h : x.val/2=y.val/2) :
    (rev n s x).val/2=(rev n s y).val/2 := by
  rw [rev_val, rev_val, min_eq_right hs]
  split_ifs <;> omega

private theorem even_prefix_exclusion {n m k : ℕ} (hn : 3≤n) (hmn : m≤n) (hkn : k≤n)
    (heN : n%2=0) (heM : m%2=0) (heK : k%2=0) : group n m k ≠ ⊤ := by
  have hG : group n m k ≤ relStab n (fun x y => x.val/2=y.val/2) :=
    group_le_relStab (rev_preserves_consecutive_pairs le_rfl heN)
      (rev_preserves_consecutive_pairs hmn heM) (rev_preserves_consecutive_pairs hkn heK)
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  let w : Fin n := ⟨2,by omega⟩
  intro htop
  have hmem : swap v w ∈ group n m k := htop ▸ Subgroup.mem_top _
  have hp := (hG hmem : swap v w ∈ relStab n (fun x y => x.val/2=y.val/2))
  have huv : u.val/2=v.val/2 := by
    change (0:ℕ)/2=1/2
    decide
  have hbad := (hp u v).mpr huv
  rw [swap_apply_left, swap_apply_of_ne_of_ne (by
    intro h; have := congrArg Fin.val h; simp [u,v] at this) (by
    intro h; have := congrArg Fin.val h; simp [u,w] at this)] at hbad
  change (0:ℕ)/2=2/2 at hbad
  omega

/-- The actual prefix reversals cannot generate the symmetric group when
the two deficiencies have a common factor. -/
theorem coprime_of_group_eq_top {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    (htop : group n m k = ⊤) : Nat.Coprime (n-m) (n-k) := by
  by_contra h
  let g := Nat.gcd (n-m) (n-k)
  have hgM : g ∣ n-m := Nat.gcd_dvd_left _ _
  have hgK : g ∣ n-k := Nat.gcd_dvd_right _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg1 : g ≠ 1 := h
  have hn : 3≤n := by omega
  by_cases hg : 3≤g
  · obtain ⟨v,hv⟩ := exists_not_endpointResidue hn hg
    exact endpointResidue_exclusion (by omega) hmn.le (by omega) hgM hgK v hv htop
  · have hg2 : g=2 := by omega
    by_cases hnEven : n%2=0
    · rw [hg2] at hgM hgK
      have hmEven : m%2=0 := by
        have := Nat.mod_eq_zero_of_dvd hgM
        omega
      have hkEven : k%2=0 := by
        have := Nat.mod_eq_zero_of_dvd hgK
        omega
      exact even_prefix_exclusion hn hmn.le (by omega) hnEven hmEven hkEven htop
    · let v : Fin n := ⟨1,by omega⟩
      have hv : ¬ endpointResidue n g v := by
        change ¬ (1%g=0 ∨ (n-1-1)%g=0)
        rw [hg2]
        omega
      exact endpointResidue_exclusion (by omega) hmn.le (by omega) hgM hgK v hv htop


private def prefixHalf (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x.val < min n s/2)

@[simp] private theorem mem_prefixHalf {n s : ℕ} {x : Fin n} :
    x ∈ prefixHalf n s ↔ x.val < min n s/2 := by simp [prefixHalf]

private noncomputable def reversalEdges (n s : ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact (prefixHalf n s).image (fun x => s(x,rev n s x))

private theorem card_reversalEdges_le (n s : ℕ) :
    (reversalEdges n s).card ≤ min n s/2 := by
  classical
  apply Finset.card_image_le.trans
  have hmap : (prefixHalf n s).card ≤ (Finset.range (min n s/2)).card :=
    Finset.card_le_card_of_injOn Fin.val
      (fun x hx => Finset.mem_range.mpr (mem_prefixHalf.mp hx)) Fin.val_injective.injOn
  simpa using hmap

private theorem reversal_edge_mem {n s : ℕ} {x : Fin n} (hx : rev n s x ≠ x) :
    s(x,rev n s x) ∈ reversalEdges n s := by
  classical
  have hval : x.val < min n s := by
    by_contra hn
    apply hx
    exact Fin.ext (by simp [rev_val, hn])
  have hrev : (rev n s x).val = min n s-1-x.val := by simp [rev_val,hval]
  by_cases h : x ∈ prefixHalf n s
  · exact Finset.mem_image_of_mem _ h
  · have hr : rev n s x ∈ prefixHalf n s := by
      simp only [mem_prefixHalf] at h ⊢
      have hneq : (rev n s x).val ≠ x.val := fun e => hx (Fin.ext e)
      omega
    have he := Finset.mem_image_of_mem (fun y => s(y,rev n s y)) hr
    have hrr : rev n s (rev n s x) = x := (rev n s).left_inv x
    simpa only [reversalEdges, hrr, Sym2.eq_swap] using he

private noncomputable def moveEdgeSet (n m k : ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact reversalEdges n n ∪ reversalEdges n m ∪ reversalEdges n k

private noncomputable def moveGraph (n m k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (moveEdgeSet n m k : Set (Sym2 (Fin n)))

private theorem rev_is_adj_in_moveGraph {n m k s : ℕ} {x : Fin n}
    (hs : s=n ∨ s=m ∨ s=k) (hx : rev n s x ≠ x) :
    (moveGraph n m k).Adj x (rev n s x) := by
  classical
  rw [moveGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_,hx.symm⟩
  change s(x,rev n s x) ∈ moveEdgeSet n m k
  simp only [moveEdgeSet, Finset.mem_union]
  have he := reversal_edge_mem hx
  rcases hs with rfl | rfl | rfl
  · exact Or.inl (Or.inl he)
  · exact Or.inl (Or.inr he)
  · exact Or.inr he

private theorem moveGraph_edge_card_le {n m k : ℕ} (hm : m ≤ n) (hk : k ≤ n) :
    Nat.card (moveGraph n m k).edgeSet ≤ n/2+m/2+k/2 := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hsub : (moveGraph n m k).edgeFinset ⊆ moveEdgeSet n m k := by
    intro e he
    have hh := SimpleGraph.mem_edgeFinset.mp he
    rw [moveGraph, SimpleGraph.edgeSet_fromEdgeSet] at hh
    exact hh.1
  apply (Finset.card_le_card hsub).trans
  unfold moveEdgeSet
  exact (Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add (by simpa using card_reversalEdges_le n n)
        (by simpa only [min_eq_right hm] using card_reversalEdges_le n m)))
      (by simpa only [min_eq_right hk] using card_reversalEdges_le n k))

private theorem moveGraph_connected_of_top {n m k : ℕ} (hn : 0<n)
    (htop : group n m k = ⊤) : (moveGraph n m k).Connected := by
  classical
  let H := moveGraph n m k
  let S : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {p | ∀ x, H.Reachable x (p x)}
      one_mem' := fun x => SimpleGraph.Reachable.refl x
      mul_mem' := fun hp hq x => (hq x).trans (hp _)
      inv_mem' := by
        intro p hp x
        simpa using (hp (p⁻¹ x)).symm }
  have hr (s : ℕ) (hs : s=n ∨ s=m ∨ s=k) : rev n s ∈ S := by
    intro x
    by_cases hx : rev n s x=x
    · exact hx.symm ▸ SimpleGraph.Reachable.refl x
    · exact (rev_is_adj_in_moveGraph hs hx).reachable
  have hG : group n m k ≤ S := by
    rw [group, Subgroup.closure_le]
    simp [Set.insert_subset_iff, hr n (Or.inl rfl), hr m (Or.inr (Or.inl rfl)),
      hr k (Or.inr (Or.inr rfl))]
  refine { preconnected := ?_, nonempty := ⟨⟨0,hn⟩⟩ }
  intro x y
  have hm : swap x y ∈ group n m k := htop ▸ Subgroup.mem_top _
  have hp : ∀ z, H.Reachable z (swap x y z) := hG hm
  simpa only [swap_apply_left] using hp x

private theorem triangle_sparse_excluded {n m k : ℕ} (hn : 0<n)
    (hm : m≤n) (hk : k≤n) (h : n/2+m/2+k/2+1<n) : group n m k ≠ ⊤ := by
  intro htop
  have hc := moveGraph_connected_of_top hn htop
  have hed := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hed
  have := moveGraph_edge_card_le hm hk
  omega


private theorem revN_val {n : ℕ} (x : Fin n) :
    (rev n n x).val = n-1-x.val := by simp [rev_val,x.isLt]

private theorem revN_ne_of_even {n : ℕ} (hn : n%2=0) (x : Fin n) :
    rev n n x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  rw [revN_val] at hv
  have := x.isLt
  omega

private theorem revN_in_prefixHalf_iff {n : ℕ} (hn : n%2=0) (x : Fin n) :
    rev n n x ∈ prefixHalf n n ↔ x ∉ prefixHalf n n := by
  simp only [mem_prefixHalf, min_self, revN_val]
  have := x.isLt
  omega

private def edgeEndpointSum {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun x y => x.val+y.val, fun x y => Nat.add_comm x.val y.val⟩

private theorem edgeEndpointSum_of_rev {n s : ℕ} (hs : s≤n) {x : Fin n} (hx : rev n s x ≠ x) :
    edgeEndpointSum s(x,rev n s x) = s-1 := by
  have hxlt : x.val < s := by
    by_contra h
    exact hx (Fin.ext (by simp [rev_val, min_eq_right hs, h]))
  change x.val + (rev n s x).val = _
  rw [rev_val, min_eq_right hs, ite_eq_left hxlt]
  omega

private noncomputable def bridgeBit (n m k : ℕ) (v x : Fin n) : ZMod 2 := by
  classical
  exact if ((moveGraph n m k).deleteEdges {s(v,rev n n v)}).Reachable v x then 1 else 0

private theorem bridgeBit_constant_of_edge_ne {n m k : ℕ} {x y v : Fin n}
    (hxy : (moveGraph n m k).Adj x y) (h : s(x,y)≠s(v,rev n n v)) :
    bridgeBit n m k v y = bridgeBit n m k v x := by
  classical
  have hr : ((moveGraph n m k).deleteEdges {s(v,rev n n v)}).Reachable x y :=
    (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa only [Set.mem_singleton_iff]⟩).reachable
  have he :
      ((moveGraph n m k).deleteEdges {s(v,rev n n v)}).Reachable v y ↔
        ((moveGraph n m k).deleteEdges {s(v,rev n n v)}).Reachable v x :=
    ⟨fun hy => hy.trans hr.symm, fun hx => hx.trans hr⟩
  simp only [bridgeBit,he]

private theorem bridgeBit_at_endpoints {n m k : ℕ} (hT : (moveGraph n m k).IsTree)
    (he : n%2=0) (v : Fin n) :
    bridgeBit n m k v v = 1 ∧ bridgeBit n m k v (rev n n v) = 0 := by
  classical
  have ha := rev_is_adj_in_moveGraph (m := m) (k := k) (Or.inl rfl) (revN_ne_of_even he v)
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic ha
  have hf := SimpleGraph.isBridge_iff.mp hb
  exact ⟨by simp [bridgeBit], by simp [bridgeBit,hf]⟩

private noncomputable def treeColor (n m k : ℕ) (x : Fin n) : ZMod 2 :=
  ∑ v ∈ prefixHalf n n, bridgeBit n m k v x

private theorem treeColor_revN {n m k : ℕ} (hT : (moveGraph n m k).IsTree)
    (he : n%2=0) (x : Fin n) : treeColor n m k (rev n n x) = treeColor n m k x + 1 := by
  classical
  let S := prefixHalf n n
  let r := rev n n
  have hrr : r (r x)=x := r.left_inv x
  let v := if x ∈ S then x else r x
  have hv : v ∈ S := by
    by_cases hx : x ∈ S
    · simp [v,hx]
    · rw [show v=r x from ite_eq_right hx]
      exact (revN_in_prefixHalf_iff he x).mpr hx
  have heq : s(v,r v) = s(x,r x) := by
    by_cases hx : x ∈ S <;> simp [v,hx,hrr,Sym2.eq_swap]
  have hAdj := rev_is_adj_in_moveGraph (m := m) (k := k) (Or.inl rfl) (revN_ne_of_even he x)
  have hstep (a : Fin n) (ha : a∈S) :
      bridgeBit n m k a (r x) = bridgeBit n m k a x + (if a=v then 1 else 0) := by
    by_cases hav : a=v
    · subst a
      have h0 := (bridgeBit_at_endpoints hT he v).1
      have h1 := (bridgeBit_at_endpoints hT he v).2
      by_cases hx : x∈S
      · have hvx : v=x := ite_eq_left hx
        rw [hvx] at h0 h1 ⊢
        rw [h0,h1,ite_eq_left rfl]
        decide
      · have hvx : v=r x := ite_eq_right hx
        rw [hvx] at h0 h1 ⊢
        change bridgeBit n m k (r x) (r (r x)) = 0 at h1
        rw [hrr] at h1
        rw [h0,h1,ite_eq_left rfl,zero_add]
    · have hNe : s(x,r x) ≠ s(a,r a) := by
        rw [← heq]
        intro h
        rcases Sym2.eq_iff.mp h with ⟨hva,_⟩ | ⟨_,hrva⟩
        · exact hav hva.symm
        · have hrnot : r v ∉ S := fun hrv => (revN_in_prefixHalf_iff he v).mp hrv hv
          exact hrnot (hrva.symm ▸ ha)
      rw [bridgeBit_constant_of_edge_ne hAdj hNe, ite_eq_right hav, add_zero]
  change (∑ a ∈ S, bridgeBit n m k a (r x)) = _
  rw [Finset.sum_congr rfl hstep,Finset.sum_add_distrib]
  have hsum : (∑ a ∈ S, if a=v then (1:ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem v hv (fun a _ h => by simp [h]), ite_eq_left rfl]
  rw [hsum]
  rfl

private theorem treeColor_preserved {n m k s : ℕ} (hs : s=m ∨ s=k) (hsn : s<n)
    (he : n%2=0) (x : Fin n) : treeColor n m k (rev n s x) = treeColor n m k x := by
  classical
  by_cases hfix : rev n s x=x
  · rw [hfix]
  unfold treeColor
  apply Finset.sum_congr rfl
  intro v _
  have hAdj := rev_is_adj_in_moveGraph (Or.inr hs) hfix
  apply bridgeBit_constant_of_edge_ne hAdj
  intro hev
  have h := congrArg edgeEndpointSum hev
  rw [edgeEndpointSum_of_rev hsn.le hfix,
    edgeEndpointSum_of_rev le_rfl (revN_ne_of_even he v)] at h
  have hn := x.isLt
  have hmove : 0 < s := by
    by_contra hnot
    have hz : s=0 := by omega
    apply hfix
    exact Fin.ext (by simp [rev_val,hz])
  omega

private theorem exists_color_collision {n : ℕ} (hn : 3≤n) (color : Fin n → ZMod 2) :
    ∃ x y, x≠y ∧ color x=color y := by
  classical
  by_contra h
  have hinj : Function.Injective color := by
    intro x y hxy
    by_contra hne
    exact h ⟨x,y,hne,hxy⟩
  have hcard := Fintype.card_le_of_injective color hinj
  simp at hcard
  omega

private theorem even_tree_excluded {n m k : ℕ} (hn : 3≤n) (hm : m<n) (hk : k<n)
    (he : n%2=0) (hT : (moveGraph n m k).IsTree) : group n m k ≠ ⊤ := by
  classical
  let C := treeColor n m k
  let R : Fin n → Fin n → Prop := fun x y => C x=C y
  have hG : group n m k ≤ relStab n R := by
    apply group_le_relStab
    · intro x y h
      change C (rev n n x) = C (rev n n y)
      simp only [C, treeColor_revN hT he]
      exact congrArg (· + 1) h
    · intro x y h
      change C (rev n m x) = C (rev n m y)
      simp only [C, treeColor_preserved (m := m) (k := k) (Or.inl rfl) hm he]
      exact h
    · intro x y h
      change C (rev n k x) = C (rev n k y)
      simp only [C, treeColor_preserved (m := m) (k := k) (Or.inr rfl) hk he]
      exact h
  obtain ⟨x,y,hxy,hC⟩ := exists_color_collision hn C
  let z := rev n n x
  have hCz : C x ≠ C z := by
    intro hz
    have hf : C z = C x + 1 := treeColor_revN hT he x
    have hh : C x + 0 = C x + 1 := (add_zero (C x)).trans (hz.trans hf)
    exact (by decide : (0:ZMod 2) ≠ 1) (add_left_cancel hh)
  have hxz : x≠z := fun heq => hCz (congrArg C heq)
  intro htop
  have hmem : swap y z ∈ group n m k := htop ▸ Subgroup.mem_top _
  have hp := (hG hmem : swap y z ∈ relStab n R)
  have hbad := (hp x y).mpr hC
  rw [swap_apply_of_ne_of_ne hxy hxz,swap_apply_left] at hbad
  exact hCz hbad

/-- The source's sharp lower-triangle exclusion. A sparse move graph cannot
be connected. The remaining even case is a tree, and summing the cuts of
the full-reversal edges gives a nontrivial invariant two-color partition. -/
theorem triangle_of_group_eq_top {n m k : ℕ} (hk : 2≤k) (hkm : k<m) (hmn : m<n)
    (htop : group n m k = ⊤) : n≤m+k ∨ (m+k+1=n ∧ Odd n) := by
  by_cases h : n≤m+k
  · exact Or.inl h
  have hn : 3≤n := by omega
  by_cases hsparse : n/2+m/2+k/2+1<n
  · exact (triangle_sparse_excluded (by omega) hmn.le (hkm.le.trans hmn.le) hsparse htop).elim
  by_cases he : n%2=0
  · have hc := moveGraph_connected_of_top (by omega : 0<n) htop
    have hedge := hc.card_vert_le_card_edgeSet_add_one
    have hUpper := moveGraph_edge_card_le hmn.le (hkm.le.trans hmn.le)
    have hcard : Nat.card (moveGraph n m k).edgeSet+1 = Nat.card (Fin n) := by
      rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at hedge ⊢
      omega
    have ht := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,hcard⟩
    exact (even_tree_excluded hn hmn (hkm.trans hmn) he ht htop).elim
  · exact Or.inr ⟨by omega, Nat.odd_iff.mpr (by omega)⟩

/-- Both previously cited exclusions now follow from the concrete prefix reversals. -/
theorem priorExclusions_proved : PriorExclusions :=
  ⟨coprime_of_group_eq_top, triangle_of_group_eq_top⟩

#print axioms coprime_of_group_eq_top
#print axioms triangle_of_group_eq_top
#print axioms priorExclusions_proved

end KiwiLean.Wave16_2
