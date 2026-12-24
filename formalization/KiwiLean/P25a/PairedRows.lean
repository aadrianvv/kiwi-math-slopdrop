import KiwiLean.P25a.LocalRows

/-! R407, PATCHES §4. If every second-column point has a crossing test
on the first column, the second column is itself a carrier. The proof
uses only singleton contact on totally indiscernible rows. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α τ : Type*} {G : GroupOn α} {I Y : ℚ → α} {k : ℕ}

def Paired (G : GroupOn α) (I Y : ℚ → α) :=
  ∀ n (p q : Fin n ↪o ℚ), ∃ g : G,
    (∀ i, g.val (I (p i)) = I (q i)) ∧ ∀ i, g.val (Y (p i)) = Y (q i)

namespace Paired

theorem swap (h : Paired G I Y) : Paired G Y I := by
  intro n p q
  obtain ⟨g,f,d⟩ := h n p q
  exact ⟨g,d,f⟩

theorem ind (h : Paired G I Y) : OrbitIndiscernibleOn G I Set.univ ∅ := by
  intro n p q _ _
  obtain ⟨g,f,_⟩ := h n p q
  exact ⟨g,g.property,by simp,f⟩

theorem move [Fintype τ] (h : Paired G I Y) (p q : τ → ℚ) (inj : Function.Injective p)
    (ord : ∀ i j, p i < p j → q i < q j) :
    ∃ g : G, (∀ i, g.val (I (p i)) = I (q i)) ∧ ∀ i, g.val (Y (p i)) = Y (q i) := by
  let : LinearOrder τ := LinearOrder.lift' p inj
  let P : τ ↪o ℚ := .ofStrictMono p (fun _ _ lt => lt)
  let Q : τ ↪o ℚ := .ofStrictMono q (fun a b lt => ord a b lt)
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,l,r⟩ := h _ (e.toOrderEmbedding.trans P) (e.toOrderEmbedding.trans Q)
  refine ⟨g,fun i => ?_,fun i => ?_⟩
  · have H := l (e.symm i)
    change g.val (I (p (e (e.symm i))))=I (q (e (e.symm i))) at H
    simpa only [e.apply_symm_apply] using H
  · have H := r (e.symm i)
    change g.val (Y (p (e (e.symm i))))=Y (q (e (e.symm i))) at H
    simpa only [e.apply_symm_apply] using H

theorem before (h : Paired G I Y) (t : ℚ) : OrbitIndiscernibleOn G I (Set.Iio t) {Y t} := by
  intro n p q hp hq
  let a (i : Option (Fin n)) := i.elim t p
  let b (i : Option (Fin n)) := i.elim t q
  have inj : Function.Injective a := by
    rintro (_|i) (_|j) e
    · rfl
    · exact ((show p j < t from hp j).ne e.symm).elim
    · exact ((show p i < t from hp i).ne e).elim
    · exact congrArg some (p.injective e)
  have ord : ∀ i j, a i < a j → b i < b j := by
    rintro (_|i) (_|j) lt
    · exact (lt_irrefl _ lt).elim
    · exact (lt_asymm lt (show p j < t from hp j)).elim
    · exact hq i
    · exact q.strictMono (p.lt_iff_lt.mp lt)
  obtain ⟨g,l,r⟩ := h.move a b inj ord
  exact ⟨g,g.property,fun x hx => (mem_singleton.mp hx).symm ▸
    (show g.val (Y t) = Y t from r none),fun i => l (some i)⟩

private theorem fixed_distinct (h : Paired G I Y) (tr : ∀ a, Tracks G I (Y a) a k)
    (a b : ℚ) (lt : a < b) : Y a ≠ Y b := by
  obtain ⟨P,hP,cP⟩ := (Set.Iio_infinite a).exists_subset_card_eq k
  obtain ⟨Q,hQ,cQ⟩ := (Set.Ioo_infinite lt).exists_subset_card_eq k
  intro eq
  apply tr a (P.orderEmbOfFin cP) (Q.orderEmbOfFin cQ)
    (fun i => hP (P.orderEmbOfFin_mem cP i)) (fun i => (hQ (Q.orderEmbOfFin_mem cQ i)).1)
  rw [eq,range_orderEmbOfFin,range_orderEmbOfFin]
  exact (h.before b).mono (fun _ ht => ht.elim
    (fun hp => lt_trans (hP hp) lt) (fun hq => (hQ hq).2))

theorem second_carrier (h : Paired G I Y) (laws : RowLaws G)
    (tr : ∀ a, Tracks G I (Y a) a k) : ∃ J : ℚ ↪ α, (J : ℚ → α) = Y ∧ Carrier G J := by
  classical
  have inj : Function.Injective Y := by
    intro a b eq
    exact le_antisymm (le_of_not_gt (fun lt => h.fixed_distinct tr _ _ lt eq.symm))
      (le_of_not_gt (fun lt => h.fixed_distinct tr _ _ lt eq))
  let J : ℚ ↪ α := ⟨Y,inj⟩
  refine ⟨J,rfl,?_⟩
  by_contra no
  have row := row_of_not_carrier (I := J) h.swap.ind no
  obtain ⟨P,hP,cP⟩ := (Set.Iio_infinite (0 : ℚ)).exists_subset_card_eq k
  obtain ⟨Q,hQ,cQ⟩ := (Set.Ioo_infinite (show (1 : ℚ) < 2 by decide)).exists_subset_card_eq k
  let D := (P ∪ Q).image I
  obtain ⟨U,_,out⟩ := laws.used row D
  obtain ⟨a,ma,oa⟩ := ((Set.Ioo_infinite (show (0 : ℚ) < 1 by decide)).sdiff
    (U.finite_toSet.preimage inj.injOn)).nonempty
  obtain ⟨b,mb,ob⟩ := ((Set.Ioi_infinite (2 : ℚ)).sdiff
    (U.finite_toSet.preimage inj.injOn)).nonempty
  have fa := out (Y a) ⟨a,rfl⟩ oa
  have fb := out (Y b) ⟨b,rfl⟩ ob
  obtain ⟨g,fg,_,gb⟩ := laws.free row fa.1 fb.1 D (fun z hz => ⟨fa.2 z hz,fb.2 z hz⟩)
  apply tr a (P.orderEmbOfFin cP) (Q.orderEmbOfFin cQ)
    (fun i => lt_trans (hP (P.orderEmbOfFin_mem cP i)) ma.1)
    (fun i => ma.2.trans (hQ (Q.orderEmbOfFin_mem cQ i)).1)
  rw [range_orderEmbOfFin,range_orderEmbOfFin]
  have sub : (↑P : Set ℚ) ∪ ↑Q ⊆ Set.Iio b := by
    intro z hz
    rcases hz with hp|hq
    · exact lt_trans (hP hp) (lt_trans (by decide : (0 : ℚ) < 2) mb)
    · exact lt_trans (hQ hq).2 mb
  intro n p q hp hq
  obtain ⟨f,hf,fix,d⟩ := h.before b n p q (fun i => sub (hp i)) (fun i => sub (hq i))
  have mem {t : ℚ} (ht : t ∈ (↑P : Set ℚ) ∪ ↑Q) : I t ∈ D :=
    mem_image_of_mem I (mem_union.mpr ht)
  exact translate_test g gb (fun i => fg _ (mem (hp i))) (fun i => fg _ (mem (hq i)))
    ⟨f,hf,fix,d⟩

end Paired
#print axioms Paired.second_carrier
end KiwiLean.P25a
