import KiwiLean.R209.TaggedWord
import KiwiLean.R209.BlockProjection
import KiwiLean.R209.BlockIntervals

/-!
# R209 §5.2: actual fibers of the concrete tagged template word

A natural-indexed observation is restricted to the actual finite
concatenation. The extension outside it uses a fresh marker that
retains the index, so it cannot manufacture a repeated letter.
Every fiber is reindexed by its true within-block offsets, and the
concrete `TemplateBlocks` comparison theorems apply.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- The bounded observation of an actual finite word. -/
def observeFinite {α : Type*} {n : ℕ} (word : Fin n → α) (i : ℕ) : Option α :=
  if h : i < n then some (word ⟨i, h⟩) else none

@[simp] theorem observeFinite_at {α : Type*} {n : ℕ} (word : Fin n → α) (i : Fin n) :
    observeFinite word i.val = some (word i) := by
  simp [observeFinite, i.isLt]

/-- A label as an equality-decidable triple. This does not merge any
two of the original block labels. -/
def blockLabelCode {p t : ℕ} (label : BlockLabel p t) : ZMod p × ZMod p × Fin t :=
  (label.index, label.primaryValue, label.group)

theorem blockLabelCode_injective {p t : ℕ} :
    Function.Injective (blockLabelCode : BlockLabel p t → ZMod p × ZMod p × Fin t) := by
  rintro ⟨i, a, g⟩ ⟨i', a', g'⟩ eq
  obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ a = a' ∧ g = g' := by
    simpa [blockLabelCode] using eq
  rfl

variable {p t N : ℕ} [Fact p.Prime]

/-- The actual untagged letters of the template word on valid positions.
Out-of-range positions carry different fresh markers. -/
def literalNatBlockWord (labels : Fin N → BlockLabel p t) (templates : Fin N → SlotTemplate p (p / t))
    (i : ℕ) : Letter (ZMod p) ⊕ ℕ :=
  if h : i < N * (p / t * p) then Sum.inl ((taggedWord labels templates ⟨i, h⟩).2) else Sum.inr i

private theorem literalNatBlockWord_at (labels : Fin N → BlockLabel p t)
    (templates : Fin N → SlotTemplate p (p / t)) (positive : 0 < p / t * p)
    {i : ℕ} (inside : i < N * (p / t * p)) (j : Fin N) (block : i / (p / t * p) = j.val) :
    literalNatBlockWord labels templates i =
      Sum.inl (blockWord (labels j).index (labels j).primaryValue (labels j).group.val
        (templates j) ⟨i % (p / t * p), Nat.mod_lt _ positive⟩) := by
  have blockEq : wordBlockNumber (length := p / t * p) ⟨i, inside⟩ = j := Fin.ext block
  have offsetEq : wordBlockOffset (n := N) (length := p / t * p) ⟨i, inside⟩ =
      (⟨i % (p / t * p), Nat.mod_lt _ positive⟩ : Fin (p / t * p)) := Fin.ext rfl
  simp only [literalNatBlockWord, dite_eq_left inside, taggedWord, blockEq, offsetEq]

/-- Injectivity inside an actual block of the finite template word. The
unused extension positions are injective too, by fresh index markers. -/
theorem literalNatBlockWord_uniqueWithin (labels : Fin N → BlockLabel p t)
    (templates : Fin N → SlotTemplate p (p / t)) (positive : 0 < p / t * p)
    {i j : ℕ} (sameBlock : i / (p / t * p) = j / (p / t * p))
    (sameLetter : literalNatBlockWord labels templates i = literalNatBlockWord labels templates j) :
    i = j := by
  by_cases iIn : i < N * (p / t * p) <;> by_cases jIn : j < N * (p / t * p)
  · let k : Fin N := ⟨i / (p / t * p), (Nat.div_lt_iff_lt_mul positive).mpr iIn⟩
    rw [literalNatBlockWord_at labels templates positive iIn k rfl,
      literalNatBlockWord_at labels templates positive jIn k sameBlock.symm] at sameLetter
    have offsets := blockWord_injective (labels k).index (labels k).primaryValue
      (labels k).group_fits (templates k) (Sum.inl.inj sameLetter)
    have remainders := congrArg Fin.val offsets
    have first := Nat.mod_add_div i (p / t * p)
    have second := Nat.mod_add_div j (p / t * p)
    change i % (p / t * p) = j % (p / t * p) at remainders
    rw [sameBlock, remainders] at first
    exact first.symm.trans second
  · simp [literalNatBlockWord, iIn, jIn] at sameLetter
  · simp [literalNatBlockWord, iIn, jIn] at sameLetter
  · simpa [literalNatBlockWord, iIn, jIn] using sameLetter

/-- Interpret an actual finite tagged matching in the natural-indexed
model used by the parity/interval proof. It preserves every pair. -/
theorem actualTaggedMatching_lifts (labels : Fin N → BlockLabel p t)
    (templates : Fin N → SlotTemplate p (p / t)) {lo hi : ℕ}
    (hiIn : hi ≤ N * (p / t * p)) {pairs : List IndexPair}
    (valid : MatchesIn (observeFinite (taggedWord labels templates)) lo hi pairs) :
    MatchesIn (parityTagged (p / t * p) (literalNatBlockWord labels templates)) lo hi pairs := by
  intro q hq
  obtain ⟨low₁, low₂, hi₁, hi₂, different, matched⟩ := valid q hq
  have firstIn := hi₁.trans_le hiIn
  have secondIn := hi₂.trans_le hiIn
  have equality :
      taggedWord labels templates ⟨q.1, firstIn⟩ = taggedWord labels templates ⟨q.2, secondIn⟩ := by
    simpa [observeFinite, firstIn, secondIn] using matched
  refine ⟨low₁, low₂, hi₁, hi₂, different, Prod.ext ?_ ?_⟩
  · exact congrArg (fun x => x.1.val) equality
  · simpa only [parityTagged, literalNatBlockWord, dite_eq_left firstIn, dite_eq_left secondIn] using
      congrArg (fun x : Fin 2 × Letter (ZMod p) => (Sum.inl x.2 : Letter (ZMod p) ⊕ ℕ)) equality

private theorem mod_lt_mod_of_div_eq {i j length : ℕ} (increasing : i < j)
    (sameBlock : i / length = j / length) : i % length < j % length := by
  have first := Nat.mod_add_div i length
  have second := Nat.mod_add_div j length
  rw [sameBlock] at first
  omega

/-- Every actual fiber satisfies the corresponding local template
comparison. The projection has not guessed a witness: its indexed
entries are the original pairs, and their genuine modulo offsets
increase strictly on both sides. -/
theorem literal_blockFiber_bound {T : Type*} [DecidableEq T]
    (labels : Fin N → BlockLabel p t) (indices : Fin N → T) (lookup : T → SlotTemplate p (p / t))
    (positive : 0 < p / t * p) (scoreCap : ℕ)
    (tableBound : ∀ u v : T, u ≠ v → templateScore (lookup u) (lookup v) ≤ scoreCap)
    {lo hi : ℕ} (hiIn : hi ≤ N * (p / t * p)) {pairs : List IndexPair}
    (valid : MatchesIn
      (parityTagged (p / t * p) (literalNatBlockWord labels (fun j => lookup (indices j)))) lo hi pairs)
    (q : IndexPair) (qIn : q ∈ compressedBlockPairs (fun i => i / (p / t * p)) pairs)
    (strict : StrictIncreasingPairs (blockPairFiber (fun i => i / (p / t * p)) q pairs)) :
    (blockPairFiber (fun i => i / (p / t * p)) q pairs).length ≤
      if observeFinite (blockLabelCode ∘ labels) q.1 = observeFinite (blockLabelCode ∘ labels) q.2 then
        if observeFinite indices q.1 = observeFinite indices q.2 then p / t * p else scoreCap
      else 2 := by
  let L := p / t * p
  let templates : Fin N → SlotTemplate p (p / t) := fun k => lookup (indices k)
  let fiber := blockPairFiber (fun i => i / L) q pairs
  obtain ⟨w, wIn, wProj⟩ := mem_compressedBlockPairs.mp qIn
  obtain ⟨_, _, wFirst, wSecond, _, _⟩ := valid w wIn
  have qFirst : q.1 < N := by
    have before := (Nat.div_lt_iff_lt_mul positive).mpr (wFirst.trans_le hiIn)
    exact (congrArg Prod.fst wProj) ▸ before
  have qSecond : q.2 < N := by
    have before := (Nat.div_lt_iff_lt_mul positive).mpr (wSecond.trans_le hiIn)
    exact (congrArg Prod.snd wProj) ▸ before
  let a : Fin N := ⟨q.1, qFirst⟩
  let b : Fin N := ⟨q.2, qSecond⟩
  let u (i : Fin fiber.length) : Fin L := ⟨(fiber.get i).1 % L, Nat.mod_lt _ positive⟩
  let v (i : Fin fiber.length) : Fin L := ⟨(fiber.get i).2 % L, Nat.mod_lt _ positive⟩
  have data (i : Fin fiber.length) :
      fiber.get i ∈ pairs ∧ (fiber.get i).1 / L = a.val ∧ (fiber.get i).2 / L = b.val := by
    obtain ⟨belongs, proj⟩ := mem_blockPairFiber.mp (List.get_mem fiber i)
    exact ⟨belongs, congrArg Prod.fst proj, congrArg Prod.snd proj⟩
  have uStrict : StrictMono u := by
    intro j k before
    have original := (List.pairwise_iff_getElem.mp strict) j.val k.val j.isLt k.isLt before
    exact mod_lt_mod_of_div_eq original.1 ((data j).2.1.trans (data k).2.1.symm)
  have vStrict : StrictMono v := by
    intro j k before
    have original := (List.pairwise_iff_getElem.mp strict) j.val k.val j.isLt k.isLt before
    exact mod_lt_mod_of_div_eq original.2 ((data j).2.2.trans (data k).2.2.symm)
  have matching (i : Fin fiber.length) :
      blockWord (labels a).index (labels a).primaryValue (labels a).group.val (templates a) (u i) =
      blockWord (labels b).index (labels b).primaryValue (labels b).group.val (templates b) (v i) := by
    obtain ⟨_, _, first, second, _, equality⟩ := valid (fiber.get i) (data i).1
    have e := congrArg Prod.snd equality
    change literalNatBlockWord labels templates (fiber.get i).1 =
      literalNatBlockWord labels templates (fiber.get i).2 at e
    rw [literalNatBlockWord_at labels templates positive (first.trans_le hiIn) a (data i).2.1,
      literalNatBlockWord_at labels templates positive (second.trans_le hiIn) b (data i).2.2] at e
    exact Sum.inl.inj e
  have labelEq : (observeFinite (blockLabelCode ∘ labels) q.1 =
      observeFinite (blockLabelCode ∘ labels) q.2) ↔ labels a = labels b := by
    simp only [observeFinite, dite_eq_left qFirst, dite_eq_left qSecond, Function.comp_apply,
      Option.some.injEq]
    exact blockLabelCode_injective.eq_iff
  have indexEq : (observeFinite indices q.1 = observeFinite indices q.2) ↔ indices a = indices b := by
    simp only [observeFinite, dite_eq_left qFirst, dite_eq_left qSecond, Option.some.injEq, a, b]
  by_cases equalLabel : labels a = labels b
  · simp only [ite_eq_left (labelEq.mpr equalLabel)]
    by_cases equalIndex : indices a = indices b
    · simp only [ite_eq_left (indexEq.mpr equalIndex)]
      simpa using Fintype.card_le_of_injective u uStrict.injective
    · simp only [ite_eq_right (fun h => equalIndex (indexEq.mp h))]
      have sameKind (i : Fin fiber.length) :
          blockWord (labels a).index (labels a).primaryValue (labels a).group.val (templates a) (u i) =
          blockWord (labels a).index (labels a).primaryValue (labels a).group.val (templates b) (v i) := by
        simpa only [← equalLabel] using matching i
      exact (blockWord_same_label_match_length_le_score (labels a).index (labels a).primaryValue
        (labels a).group_fits (templates a) (templates b) u v uStrict vStrict sameKind).trans
          (tableBound _ _ equalIndex)
  · simp only [ite_eq_right (fun h => equalLabel (labelEq.mp h))]
    by_cases equalPrimaryIndex : (labels a).index = (labels b).index
    · have differentData : ((labels a).primaryValue, (labels a).group.val) ≠
          ((labels b).primaryValue, (labels b).group.val) := by
        intro eq
        have groupEq : (labels a).group = (labels b).group := Fin.ext (congrArg Prod.snd eq)
        apply equalLabel
        apply blockLabelCode_injective
        have valueEq : (labels a).primaryValue = (labels b).primaryValue :=
          congrArg (fun z : ZMod p × ℕ => z.1) eq
        exact Prod.ext equalPrimaryIndex (Prod.ext valueEq groupEq)
      by_contra! tooMany
      change 2 < fiber.length at tooMany
      let i : Fin fiber.length := ⟨0, Nat.zero_lt_of_lt tooMany⟩
      have sameKind := matching i
      rw [← equalPrimaryIndex] at sameKind
      exact (blockWord_ne_of_distinct_labels_same_index (labels a).index differentData
        (labels a).group_fits (labels b).group_fits (templates a) (templates b) (u i) (v i)) sameKind
    · exact blockWord_distinct_index_match_length_le_two equalPrimaryIndex
        (labels a).primaryValue (labels b).primaryValue (labels a).group_fits (labels b).group_fits
        (templates a) (templates b) u v uStrict vStrict matching

#print axioms literalNatBlockWord_uniqueWithin
#print axioms actualTaggedMatching_lifts
#print axioms literal_blockFiber_bound

end KiwiLean.R209
