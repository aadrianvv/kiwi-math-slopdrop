import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic

/-!
# R209: longest common subsequences of finite orders

The LCS is the largest subset on which the induced orders agree. This
representation lets a lexicographic comparison split into an ordered
set of outer blocks and independent optimal choices inside the blocks.
-/

namespace KiwiLean.R209

variable {A B C D E H : Type*}

/-- The two key functions induce the same strict order on the selected letters. -/
def OrderAgreement [LT C] [LT D] (left : A → C) (right : A → D) (s : Finset A) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, left a < left b ↔ right a < right b

/-- All subsets compatible with both orders. -/
noncomputable def agreeingSubsets [Fintype A] [LT C] [LT D]
    (left : A → C) (right : A → D) : Finset (Finset A) := by
  classical
  exact Finset.univ.powerset.filter (OrderAgreement left right)

theorem mem_agreeingSubsets [Fintype A] [LT C] [LT D]
    {left : A → C} {right : A → D} {s : Finset A} :
    s ∈ agreeingSubsets left right ↔ OrderAgreement left right s := by
  classical
  simp [agreeingSubsets]

/-- Maximum cardinality of an agreeing subset. For injective keys this is
the usual longest common subsequence length of the two sorted orders. -/
noncomputable def commonOrderLength [Fintype A] [LT C] [LT D]
    (left : A → C) (right : A → D) : ℕ :=
  (agreeingSubsets left right).sup Finset.card

theorem card_le_commonOrderLength [Fintype A] [LT C] [LT D]
    {left : A → C} {right : A → D} {s : Finset A} (hs : OrderAgreement left right s) :
    s.card ≤ commonOrderLength left right :=
  Finset.le_sup (f := Finset.card) (mem_agreeingSubsets.2 hs)

theorem exists_agreement_with_max_card [Fintype A] [LT C] [LT D]
    (left : A → C) (right : A → D) :
    ∃ s, OrderAgreement left right s ∧ s.card = commonOrderLength left right := by
  have empty_agrees : OrderAgreement left right (∅ : Finset A) := by
    intro a ha
    simp at ha
  obtain ⟨s, hs, size⟩ :=
    Finset.exists_mem_eq_sup (agreeingSubsets left right)
      ⟨∅, mem_agreeingSubsets.2 empty_agrees⟩ Finset.card
  exact ⟨s, mem_agreeingSubsets.1 hs, size.symm⟩

theorem commonOrderLength_le [Fintype A] [LT C] [LT D]
    {left : A → C} {right : A → D} {k : ℕ}
    (upper : ∀ s, OrderAgreement left right s → s.card ≤ k) :
    commonOrderLength left right ≤ k := by
  obtain ⟨s, hs, size⟩ := exists_agreement_with_max_card left right
  simpa only [size] using upper s hs

/-- Restricting the alphabet along an embedding cannot increase the LCS. -/
theorem commonOrderLength_comp_embedding_le [Fintype A] [Fintype B] [LT C] [LT D]
    (e : A ↪ B) (left : B → C) (right : B → D) :
    commonOrderLength (left ∘ e) (right ∘ e) ≤ commonOrderLength left right := by
  obtain ⟨s, hs, size⟩ := exists_agreement_with_max_card (left ∘ e) (right ∘ e)
  have agreeImage : OrderAgreement left right (s.map e) := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
    exact hs x hx y hy
  simpa only [Finset.card_map, size] using card_le_commonOrderLength agreeImage

/-- Relabelling by a bijection preserves the exact LCS. -/
theorem commonOrderLength_comp_equiv [Fintype A] [Fintype B] [LT C] [LT D]
    (e : A ≃ B) (left : B → C) (right : B → D) :
    commonOrderLength (left ∘ e) (right ∘ e) = commonOrderLength left right := by
  apply le_antisymm (commonOrderLength_comp_embedding_le e.toEmbedding left right)
  simpa [Function.comp_def] using
    commonOrderLength_comp_embedding_le e.symm.toEmbedding (left ∘ e) (right ∘ e)

/-- A finite sequence increasing in both keys has length at most the LCS. -/
theorem le_commonOrderLength_of_strictMono [Fintype A] [LinearOrder C] [LinearOrder D]
    {left : A → C} {right : A → D} {m : ℕ} (f : Fin m → A)
    (hl : StrictMono (left ∘ f)) (hr : StrictMono (right ∘ f)) :
    m ≤ commonOrderLength left right := by
  classical
  have injective : Function.Injective f := fun _ _ h => hl.injective (congrArg left h)
  let s := Finset.univ.image f
  have compatible : OrderAgreement left right s := by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
    exact hl.lt_iff_lt.trans hr.lt_iff_lt.symm
  have size : s.card = m := by
    simp [s, Finset.card_image_of_injective _ injective]
  simpa only [size] using card_le_commonOrderLength compatible

/-- Conversely, sorting an optimal agreeing subset in the left key produces an
actual sequence strictly increasing in both keys. -/
theorem exists_strictMono_commonOrderLength [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (injective : Function.Injective left) :
    ∃ f : Fin (commonOrderLength left right) → A,
      StrictMono (left ∘ f) ∧ StrictMono (right ∘ f) := by
  classical
  obtain ⟨s, hs, size⟩ := exists_agreement_with_max_card left right
  have keySize : (s.image left).card = commonOrderLength left right := by
    rwa [Finset.card_image_of_injective _ injective]
  let key := (s.image left).orderEmbOfFin keySize
  have source (i : Fin (commonOrderLength left right)) :
      ∃ a ∈ s, left a = key i :=
    Finset.mem_image.1 ((s.image left).orderEmbOfFin_mem keySize i)
  choose f hf hKey using source
  have leftOrdered : StrictMono (left ∘ f) := by
    intro i j ij
    change left (f i) < left (f j)
    rw [hKey, hKey]
    exact key.strictMono ij
  exact ⟨f, leftOrdered, fun i j ij => (hs _ (hf i) _ (hf j)).1 (leftOrdered ij)⟩

/-- Comparing identical keys keeps the entire alphabet. -/
theorem commonOrderLength_refl [Fintype A] [LT C] (key : A → C) :
    commonOrderLength key key = Fintype.card A := by
  classical
  apply le_antisymm
  · exact commonOrderLength_le fun s _ => Finset.card_le_univ s
  · simpa only [Finset.card_univ] using
      card_le_commonOrderLength (s := Finset.univ)
        (left := key) (right := key) (by intro a _ b _; rfl)

section Lexicographic

variable [LinearOrder C] [LinearOrder D] [LinearOrder E] [LinearOrder H]

/-- Lexicographic order with a separate comparison inside each outer fibre. -/
def fibreOrderKey (outer : A → C) (inner : A → B → E) (z : A × B) : C ×ₗ E :=
  toLex (outer z.1, inner z.1 z.2)

private theorem fibreOrderKey_lt_of_ne (outer : A → C) (inner : A → B → E)
    (injective : Function.Injective outer) {a a' : A} (ne : a ≠ a') (b b' : B) :
    fibreOrderKey outer inner (a, b) < fibreOrderKey outer inner (a', b') ↔ outer a < outer a' := by
  simp [fibreOrderKey, Prod.Lex.toLex_lt_toLex, show outer a ≠ outer a' from fun eq => ne (injective eq)]

private theorem fibreOrderKey_lt_same (outer : A → C) (inner : A → B → E)
    (a : A) (b b' : B) :
    fibreOrderKey outer inner (a, b) < fibreOrderKey outer inner (a, b') ↔
      inner a b < inner a b' := by
  simp [fibreOrderKey, Prod.Lex.toLex_lt_toLex]

variable [Fintype A] [Fintype B]
variable (left : A → C) (right : A → D) (insideLeft : A → B → E) (insideRight : A → B → H)

omit [Fintype A] in
private theorem agreement_fibre_upper (hle : Function.Injective left) (hre : Function.Injective right)
    {s : Finset (A × B)}
    (hs : OrderAgreement (fibreOrderKey left insideLeft) (fibreOrderKey right insideRight) s) :
    ∃ t, OrderAgreement left right t ∧
      s.card ≤ ∑ a ∈ t, commonOrderLength (insideLeft a) (insideRight a) := by
  classical
  let t := s.image Prod.fst
  refine ⟨t, ?_, ?_⟩
  · intro a ha a' ha'
    obtain ⟨⟨b, c⟩, hb, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨⟨b', c'⟩, hb', rfl⟩ := Finset.mem_image.1 ha'
    by_cases same : b = b'
    · subst b'
      simp
    · simpa only [fibreOrderKey_lt_of_ne left insideLeft hle same,
        fibreOrderKey_lt_of_ne right insideRight hre same] using hs (b, c) hb (b', c') hb'
  · rw [Finset.card_eq_sum_card_image Prod.fst s]
    apply Finset.sum_le_sum
    intro a _
    let fibre := s.filter (fun z => z.1 = a)
    let selected := fibre.image Prod.snd
    have fibreCard : selected.card = fibre.card := by
      apply Finset.card_image_of_injOn
      intro z hz z' hz' same
      exact Prod.ext ((Finset.mem_filter.1 hz).2.trans (Finset.mem_filter.1 hz').2.symm) same
    have fibreAgree : OrderAgreement (insideLeft a) (insideRight a) selected := by
      intro b hb b' hb'
      obtain ⟨⟨c, d⟩, hd, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨⟨c', d'⟩, hd', rfl⟩ := Finset.mem_image.1 hb'
      obtain ⟨hd, hc⟩ := Finset.mem_filter.1 hd
      obtain ⟨hd', hc'⟩ := Finset.mem_filter.1 hd'
      change c = a at hc
      change c' = a at hc'
      subst c c'
      simpa only [fibreOrderKey_lt_same left insideLeft, fibreOrderKey_lt_same right insideRight]
        using hs (a, d) hd (a, d') hd'
    rw [← fibreCard]
    exact card_le_commonOrderLength fibreAgree

private def insertFibre (a : A) : B ↪ A × B :=
  ⟨Prod.mk a, fun _ _ h => congrArg Prod.snd h⟩

omit [Fintype A] in
private theorem agreement_fibre_attained (hle : Function.Injective left) (hre : Function.Injective right)
    {t : Finset A} (ht : OrderAgreement left right t) :
    ∃ s, OrderAgreement (fibreOrderKey left insideLeft) (fibreOrderKey right insideRight) s ∧
      s.card = ∑ a ∈ t, commonOrderLength (insideLeft a) (insideRight a) := by
  classical
  choose select innerAgree innerSize using
    fun a => exists_agreement_with_max_card (insideLeft a) (insideRight a)
  let block (a : A) := (select a).map (insertFibre a)
  have disjoint : (t : Set A).PairwiseDisjoint block := by
    intro a ha b hb ne
    apply Finset.disjoint_left.2
    intro z za zb
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 za
    obtain ⟨y, _, same⟩ := Finset.mem_map.1 zb
    exact ne (congrArg Prod.fst same).symm
  let s := t.disjiUnion block disjoint
  refine ⟨s, ?_, ?_⟩
  · intro z hz z' hz'
    obtain ⟨a, ha, hz⟩ := Finset.mem_disjiUnion.1 hz
    obtain ⟨a', ha', hz'⟩ := Finset.mem_disjiUnion.1 hz'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hz'
    change fibreOrderKey left insideLeft (a, b) < fibreOrderKey left insideLeft (a', b') ↔
      fibreOrderKey right insideRight (a, b) < fibreOrderKey right insideRight (a', b')
    by_cases same : a = a'
    · subst a'
      simpa only [fibreOrderKey_lt_same left insideLeft, fibreOrderKey_lt_same right insideRight]
        using innerAgree a b hb b' hb'
    · simpa only [fibreOrderKey_lt_of_ne left insideLeft hle same,
        fibreOrderKey_lt_of_ne right insideRight hre same] using ht a ha a' ha'
  · simp only [s, Finset.card_disjiUnion, block, Finset.card_map, innerSize]

/-- The exact lexicographic LCS: among compatible outer blocks, maximize the sum
of their own LCSs. The upper bound projects a common subsequence to its blocks;
the lower bound concatenates an optimal sequence from each selected block. -/
theorem commonOrderLength_fibres (hle : Function.Injective left) (hre : Function.Injective right) :
    commonOrderLength (fibreOrderKey left insideLeft) (fibreOrderKey right insideRight) =
      (agreeingSubsets left right).sup
        (fun t => ∑ a ∈ t, commonOrderLength (insideLeft a) (insideRight a)) := by
  apply le_antisymm
  · apply commonOrderLength_le
    intro s hs
    obtain ⟨t, ht, upper⟩ := agreement_fibre_upper left right insideLeft insideRight hle hre hs
    exact upper.trans (Finset.le_sup
      (f := fun u : Finset A => ∑ a ∈ u, commonOrderLength (insideLeft a) (insideRight a))
      (mem_agreeingSubsets.2 ht))
  · apply Finset.sup_le
    intro t ht
    obtain ⟨s, hs, size⟩ :=
      agreement_fibre_attained left right insideLeft insideRight hle hre (mem_agreeingSubsets.1 ht)
    exact size ▸ card_le_commonOrderLength hs

/-- With a common outer order, the LCSs of all fibres add exactly. -/
theorem commonOrderLength_same_outer (hl : Function.Injective left) :
    commonOrderLength (fibreOrderKey left insideLeft) (fibreOrderKey left insideRight) =
      ∑ a, commonOrderLength (insideLeft a) (insideRight a) := by
  classical
  rw [commonOrderLength_fibres left left insideLeft insideRight hl hl]
  apply le_antisymm
  · apply Finset.sup_le
    intro t _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t) (fun _ _ _ => Nat.zero_le _)
  · apply Finset.le_sup
      (f := fun u : Finset A => ∑ a ∈ u, commonOrderLength (insideLeft a) (insideRight a))
    exact mem_agreeingSubsets.2 (by intro a _ b _; rfl)

/-- If the inner orders are independent of the outer letter, the two LCS
lengths multiply. -/
theorem commonOrderLength_product (hle : Function.Injective left) (hre : Function.Injective right)
    (innerLeft : B → E) (innerRight : B → H) :
    commonOrderLength (fibreOrderKey left (fun _ => innerLeft))
        (fibreOrderKey right (fun _ => innerRight)) =
      commonOrderLength left right * commonOrderLength innerLeft innerRight := by
  rw [commonOrderLength_fibres left right _ _ hle hre]
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    simp only [Finset.sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_commonOrderLength (mem_agreeingSubsets.1 ht))
  · obtain ⟨t, ht, size⟩ := exists_agreement_with_max_card left right
    have lower := Finset.le_sup (f := fun u : Finset A => ∑ _ ∈ u, commonOrderLength innerLeft innerRight)
      (mem_agreeingSubsets.2 ht)
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, size] using lower

end Lexicographic

end KiwiLean.R209
