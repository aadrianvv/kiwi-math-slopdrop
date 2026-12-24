import KiwiLean.P25a.TupleLaws

/-! Separated intervals in a tuple sequence are mutually indiscernible.
Exclusion followed by triviality gives the tail comparison used for cells. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α τ : Type*} {G : GroupOn α} {w : ℕ} {J : ℚ → Fin w → α}

theorem tuple_move_list [Fintype τ] (h : TI G J ∅) (p q : τ → ℚ) (inj : Function.Injective p)
    (ord : ∀ i j, p i < p j → q i < q j) :
    ∃ g : G, ∀ i j, g.val (J (p i) j) = J (q i) j := by
  let : LinearOrder τ := LinearOrder.lift' p inj
  let P : τ ↪o ℚ := .ofStrictMono p (fun _ _ lt => lt)
  let Q : τ ↪o ℚ := .ofStrictMono q (fun a b lt => ord a b lt)
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,_,d⟩ := h _ (e.toOrderEmbedding.trans P) (e.toOrderEmbedding.trans Q)
  refine ⟨g,fun i j => ?_⟩
  have H := d (e.symm i) j
  change g.val (J (p (e (e.symm i))) j) = J (q (e (e.symm i))) j at H
  simpa only [e.apply_symm_apply] using H

theorem tuple_gap {κ : Type} [LinearOrder κ] (h : TI G J ∅)
    (e : κ ↪o ℚ) (x : ℚ) (j : Fin w) (side : (∀ t, e t < x) ∨ ∀ t, x < e t) :
    TI G (J ∘ e) {J x j} := by
  intro n p q
  let a (i : Option (Fin n)) := i.elim x (e ∘ p)
  let b (i : Option (Fin n)) := i.elim x (e ∘ q)
  have ne (i) : e (p i) ≠ x := side.elim (fun l => (l _).ne) (fun r => (r _).ne.symm)
  have inj : Function.Injective a := by
    rintro (_|i) (_|i') eq
    · rfl
    · exact (ne i' eq.symm).elim
    · exact (ne i eq).elim
    · exact congrArg some (p.injective (e.injective eq))
  have ord : ∀ i k, a i < a k → b i < b k := by
    rintro (_|i) (_|k) lt
    · exact (lt_irrefl _ lt).elim
    · exact side.elim (fun l => (lt_asymm lt (l (p k))).elim) (fun r => r _)
    · exact side.elim (fun l => l _) (fun r => (lt_asymm lt (r (p i))).elim)
    · exact e.strictMono (q.strictMono (p.lt_iff_lt.mp (e.lt_iff_lt.mp lt)))
  obtain ⟨g,d⟩ := tuple_move_list h a b inj ord
  exact ⟨g,fun t ht => (mem_singleton.mp ht).symm ▸
    (show g.val (J x j) = J x j from d none j),fun i => d (some i)⟩

theorem TupleLaws.tail (H : TupleLaws G) : TailLaw G := by
  classical
  intro w I ind b D bad n p q hp hq
  have gap : ∃ c : ℚ, b < c ∧ (∀ i, c < p i) ∧ (∀ i, c < q i) := by
    by_cases zero : n = 0
    · subst n
      obtain ⟨c,hc⟩ := exists_gt b
      exact ⟨c,hc,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    let i : Fin n := ⟨0,Nat.pos_of_ne_zero zero⟩
    obtain ⟨c,bc,ch⟩ := exists_between (lt_min (show b < p i from hp i) (show b < q i from hq i))
    have low (j : Fin n) : i ≤ j := Nat.zero_le _
    exact ⟨c,bc,fun j => (ch.trans_le (min_le_left ..)).trans_le (p.monotone (low j)),
      fun j => (ch.trans_le (min_le_right ..)).trans_le (q.monotone (low j))⟩
  obtain ⟨c,bc,l,r⟩ := gap
  let L : Set.Iio c ↪o ℚ := OrderEmbedding.subtype _
  let R : Set.Ioi c ↪o ℚ := OrderEmbedding.subtype _
  have over : OverTuple G (I ∘ L) (I ∘ R) :=
    fun t j => tuple_gap ind L (R t) j (Or.inl (fun u => lt_trans u.property t.property))
  have back : OverTuple G (I ∘ R) (I ∘ L) :=
    fun t j => tuple_gap ind R (L t) j (Or.inr (fun u => lt_trans t.property u.property))
  have left := tuple_restrict ind L
  have right := tuple_restrict ind R
  have rd : TI G (I ∘ R) D := by
    apply H.trivial right
    intro y hy
    apply (H.exclusion left right over back y).resolve_left
    intro ok
    apply bad y hy
    intro k s t hs ht
    let u : Fin k ↪o Set.Iio c := OrderEmbedding.ofStrictMono
      (fun i => ⟨s i,lt_of_le_of_lt (hs i) bc⟩) (fun _ _ lt => s.strictMono lt)
    let v : Fin k ↪o Set.Iio c := OrderEmbedding.ofStrictMono
      (fun i => ⟨t i,lt_of_le_of_lt (ht i) bc⟩) (fun _ _ lt => t.strictMono lt)
    exact ok k u v
  let u : Fin n ↪o Set.Ioi c := OrderEmbedding.ofStrictMono
    (fun i => ⟨p i,l i⟩) (fun _ _ lt => p.strictMono lt)
  let v : Fin n ↪o Set.Ioi c := OrderEmbedding.ofStrictMono
    (fun i => ⟨q i,r i⟩) (fun _ _ lt => q.strictMono lt)
  exact rd n u v

#print axioms TupleLaws.tail
end KiwiLean.P25a
