import KiwiLean.R209.CommonOrder
import KiwiLean.R209.FiniteFieldOrders
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# R209: the literal finite blocks and their comparisons

Section 5.1 uses b consecutive secondary values and lets the template
choose the order of the p initial values independently in each slot.
The definitions use actual flattened positions, not just ranks on a set.
-/

namespace KiwiLean.R209

variable {p b : ℕ} [Fact p.Prime]

/-- A rank permutation for each of the b template slots. -/
abbrev SlotTemplate (p b : ℕ) := Fin b → (ZMod p ≃ Fin p)

/-- The literal §4 table score on two templates. -/
noncomputable def templateScore (left right : SlotTemplate p b) : ℕ :=
  ∑ j, commonOrderLength (left j) (right j)

/-- Read slots in their natural order, and read each slot's initial
coordinates in the order chosen by that slot's template. -/
def slotOrderKey (template : SlotTemplate p b) : Fin b × ZMod p → Fin b ×ₗ Fin p :=
  fibreOrderKey id (fun j x => template j x)

/-- Flatten the pair (slot, rank in slot) to its natural word position. -/
def blockPosition (template : SlotTemplate p b) : (Fin b × ZMod p) ≃ Fin (b * p) :=
  (Equiv.prodCongrRight template).trans finProdFinEquiv

omit [Fact p.Prime] in
private theorem row_major_lt_of_fst_lt {z z' : Fin b × Fin p} (before : z.1 < z'.1) :
    finProdFinEquiv z < finProdFinEquiv z' := by
  change z.2.val + p * z.1.val < z'.2.val + p * z'.1.val
  have next : z.1.val + 1 ≤ z'.1.val := before
  calc
    z.2.val + p * z.1.val < p * z.1.val + p := by have := z.2.isLt; omega
    _ = p * (z.1.val + 1) := (Nat.mul_succ _ _).symm
    _ ≤ p * z'.1.val := Nat.mul_le_mul_left p next
    _ ≤ z'.2.val + p * z'.1.val := Nat.le_add_left _ _

omit [Fact p.Prime] in
private theorem row_major_lt_iff {z z' : Fin b × Fin p} :
    finProdFinEquiv z < finProdFinEquiv z' ↔ toLex z < toLex z' := by
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy z.1 z'.1 with forward | equal | backward
  · exact ⟨fun _ => Or.inl forward, fun _ => row_major_lt_of_fst_lt forward⟩
  · change z.2.val + p * z.1.val < z'.2.val + p * z'.1.val ↔ _
    rw [equal]
    simp
  · have opposite : finProdFinEquiv z' < finProdFinEquiv z := row_major_lt_of_fst_lt backward
    simp [opposite.not_gt, backward.not_gt, backward.ne']

omit [Fact p.Prime] in
theorem blockPosition_lt_iff (template : SlotTemplate p b) {z z' : Fin b × ZMod p} :
    blockPosition template z < blockPosition template z' ↔
      slotOrderKey template z < slotOrderKey template z' :=
  row_major_lt_iff

/-- At fixed primary value a and group g, use secondary residue g*b+j and
initial coordinate x. Valid groups have (g+1)*b ≤ p, so there is no wrap. -/
def blockLetter (i a : ZMod p) (g : ℕ) (loc : Fin b × ZMod p) : Letter (ZMod p) :=
  (coordinates i).symm (a, ((g * b + loc.1.val : ℕ) : ZMod p), loc.2)

/-- The prescribed untagged block, of length b*p. -/
def blockWord (i a : ZMod p) (g : ℕ) (template : SlotTemplate p b)
    (position : Fin (b * p)) : Letter (ZMod p) :=
  blockLetter i a g ((blockPosition template).symm position)

private theorem coordinates_blockLetter (i a : ZMod p) (g : ℕ) (loc : Fin b × ZMod p) :
    coordinates i (blockLetter i a g loc) = (a, ((g * b + loc.1.val : ℕ) : ZMod p), loc.2) :=
  (coordinates i).apply_symm_apply _

@[simp] theorem primary_blockLetter (i a : ZMod p) (g : ℕ) (loc : Fin b × ZMod p) :
    primary i (blockLetter i a g loc) = a :=
  congrArg Prod.fst (coordinates_blockLetter i a g loc)

@[simp] theorem initial_blockLetter (i a : ZMod p) (g : ℕ) (loc : Fin b × ZMod p) :
    (blockLetter i a g loc).1 = loc.2 :=
  congrArg (fun z => z.2.2) (coordinates_blockLetter i a g loc)

theorem secondary_blockLetter_val (i a : ZMod p) {g : ℕ} (fit : (g + 1) * b ≤ p)
    (loc : Fin b × ZMod p) :
    (secondary i (blockLetter i a g loc)).val = g * b + loc.1.val := by
  have fieldEq : secondary i (blockLetter i a g loc) = (↑(g * b + loc.1.val) : ZMod p) :=
    congrArg (fun z => z.2.1) (coordinates_blockLetter i a g loc)
  rw [fieldEq, ZMod.val_natCast_of_lt]
  calc
    g * b + loc.1.val < g * b + b := Nat.add_lt_add_left loc.1.isLt _
    _ = (g + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ p := fit

theorem blockLetter_injective (i a : ZMod p) {g : ℕ} (fit : (g + 1) * b ≤ p) :
    Function.Injective (blockLetter (b := b) i a g) := by
  intro loc loc' same
  apply Prod.ext
  · apply Fin.ext
    have eq := congrArg (fun z => (secondary i z).val) same
    rw [secondary_blockLetter_val i a fit, secondary_blockLetter_val i a fit] at eq
    exact Nat.add_left_cancel eq
  · simpa only [initial_blockLetter] using congrArg Prod.fst same

/-- No letter repeats within a valid block. -/
theorem blockWord_injective (i a : ZMod p) {g : ℕ} (fit : (g + 1) * b ≤ p)
    (template : SlotTemplate p b) :
    Function.Injective (blockWord i a g template) :=
  (blockLetter_injective i a fit).comp (blockPosition template).symm.injective

/-- A block consists of exactly the letters with the given primary value
and a secondary representative in the specified half-open interval. -/
theorem mem_range_blockWord_iff (i a : ZMod p) {g : ℕ} (fit : (g + 1) * b ≤ p)
    (template : SlotTemplate p b) (z : Letter (ZMod p)) :
    z ∈ Set.range (blockWord i a g template) ↔
      primary i z = a ∧ g * b ≤ (secondary i z).val ∧ (secondary i z).val < (g + 1) * b := by
  have endEq : (g + 1) * b = g * b + b := by rw [Nat.add_mul, Nat.one_mul]
  constructor
  · rintro ⟨position, rfl⟩
    simp only [blockWord, primary_blockLetter, secondary_blockLetter_val i a fit, endEq, true_and]
    have upper := ((blockPosition template).symm position).1.isLt
    omega
  · rintro ⟨primaryEq, lower, upper⟩
    let j : Fin b := ⟨(secondary i z).val - g * b, by omega⟩
    let loc : Fin b × ZMod p := (j, z.1)
    refine ⟨blockPosition template loc, ?_⟩
    simp only [blockWord, Equiv.symm_apply_apply]
    apply (coordinates i).injective
    simp only [coordinates_blockLetter]
    refine Prod.ext primaryEq.symm (Prod.ext ?_ rfl)
    apply ZMod.val_injective p
    have addEq : g * b + loc.1.val = (secondary i z).val := by
      change g * b + ((secondary i z).val - g * b) = _
      omega
    rw [addEq, ZMod.natCast_zmod_val]
    rfl

/-- With the same index, distinct (primary, group) labels cannot match. -/
theorem blockWord_ne_of_distinct_labels_same_index (i : ZMod p)
    {a a' : ZMod p} {g g' : ℕ} (different : (a, g) ≠ (a', g'))
    (fit : (g + 1) * b ≤ p) (fit' : (g' + 1) * b ≤ p) (left right : SlotTemplate p b)
    (u v : Fin (b * p)) :
    blockWord i a g left u ≠ blockWord i a' g' right v := by
  intro common
  let z := blockWord i a g left u
  obtain ⟨ha, hlo, hhi⟩ := (mem_range_blockWord_iff i a fit left z).1 ⟨u, rfl⟩
  obtain ⟨ha', hlo', hhi'⟩ := (mem_range_blockWord_iff i a' fit' right z).1 ⟨v, common.symm⟩
  refine different (Prod.ext (ha.symm.trans ha') ?_)
  rcases lt_trichotomy g g' with forward | equal | backward
  · exact False.elim ((hhi.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt forward))).not_ge hlo')
  · exact equal
  · exact False.elim ((hhi'.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt backward))).not_ge hlo)

/-- Successive letters in an actual block have nondecreasing secondary
representatives, independently of the templates inside the slots. -/
theorem blockWord_secondary_mono (i a : ZMod p)
    {g : ℕ} (fit : (g + 1) * b ≤ p) (template : SlotTemplate p b) :
    Monotone fun position => (secondary i (blockWord i a g template position)).val := by
  intro u v uv
  rcases lt_or_eq_of_le uv with strict | rfl
  · let locU := (blockPosition template).symm u
    let locV := (blockPosition template).symm v
    have ordered : slotOrderKey template locU < slotOrderKey template locV :=
      (blockPosition_lt_iff template).1 (by simpa [locU, locV] using strict)
    have slots : locU.1 ≤ locV.1 :=
      Prod.Lex.monotone_fst (slotOrderKey template locU) (slotOrderKey template locV) ordered.le
    change (secondary i (blockLetter i a g locU)).val ≤ (secondary i (blockLetter i a g locV)).val
    rw [secondary_blockLetter_val i a fit, secondary_blockLetter_val i a fit]
    exact Nat.add_le_add_left slots _
  · exact le_rfl

/-- Different indices allow at most two matches between any two actual
blocks. The three-letter contradiction uses a single primary cell. -/
theorem blockWord_distinct_index_match_length_le_two {i i' : ZMod p} (different : i ≠ i')
    (a a' : ZMod p) {g g' : ℕ} (fit : (g + 1) * b ≤ p) (fit' : (g' + 1) * b ≤ p)
    (left right : SlotTemplate p b) {m : ℕ} (u v : Fin m → Fin (b * p))
    (hu : StrictMono u) (hv : StrictMono v)
    (matched : ∀ k, blockWord i a g left (u k) = blockWord i' a' g' right (v k)) :
    m ≤ 2 := by
  by_contra tooMany
  let s : Fin m := ⟨0, by omega⟩
  let t : Fin m := ⟨1, by omega⟩
  let w : Fin m := ⟨2, by omega⟩
  have st : s < t := by change 0 < (1 : ℕ); decide
  have tw : t < w := by change 1 < (2 : ℕ); decide
  let f := blockWord i a g left ∘ u
  have fInj : Function.Injective f := (blockWord_injective i a fit left).comp hu.injective
  have primaryI (k : Fin m) : primary i (f k) = a := primary_blockLetter _ _ _ _
  have primaryJ (k : Fin m) : primary i' (f k) = a' := by
    change primary i' (blockWord i a g left (u k)) = _
    rw [matched]
    exact primary_blockLetter _ _ _ _
  have secondaryI : Monotone fun k => (secondary i (f k)).val :=
    (blockWord_secondary_mono i a fit left).comp hu.monotone
  have secondaryJ : Monotone fun k => (secondary i' (f k)).val := by
    have keyEq (k : Fin m) : (secondary i' (f k)).val =
        (secondary i' (blockWord i' a' g' right (v k))).val :=
      congrArg (fun z => (secondary i' z).val) (matched k)
    intro j k jk
    change (secondary i' (f j)).val ≤ (secondary i' (f k)).val
    rw [keyEq, keyEq]
    exact blockWord_secondary_mono i' a' fit' right (hv.monotone jk)
  exact no_three_in_cell different (fun h => st.ne (fInj h)) (fun h => tw.ne (fInj h))
    ((primaryI s).trans (primaryI t).symm) ((primaryI t).trans (primaryI w).symm)
    ((primaryJ s).trans (primaryJ t).symm) ((primaryJ t).trans (primaryJ w).symm)
    (secondaryI st.le) (secondaryI tw.le) (secondaryJ st.le) (secondaryJ tw.le)

/-- Identical labels have the slot-by-slot comparison score. -/
theorem commonOrderLength_slotOrderKeys (left right : SlotTemplate p b) :
    commonOrderLength (slotOrderKey left) (slotOrderKey right) = templateScore left right :=
  commonOrderLength_same_outer _ _ _ Function.injective_id

/-- Equal templates contribute exactly the full block length. -/
theorem templateScore_refl (template : SlotTemplate p b) :
    templateScore template template = b * p := by
  unfold templateScore
  simp only [commonOrderLength_refl, ZMod.card, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul]

/-- Every common subsequence of two same-label actual blocks has at
most the template score; no comparison of adjacent blocks is assumed. -/
theorem blockWord_same_label_match_length_le_score (i a : ZMod p) {g : ℕ}
    (fit : (g + 1) * b ≤ p) (left right : SlotTemplate p b)
    {m : ℕ} (u v : Fin m → Fin (b * p)) (hu : StrictMono u) (hv : StrictMono v)
    (matched : ∀ k, blockWord i a g left (u k) = blockWord i a g right (v k)) :
    m ≤ templateScore left right := by
  let f := (blockPosition left).symm ∘ u
  have sameLoc (k : Fin m) : f k = (blockPosition right).symm (v k) :=
    blockLetter_injective i a fit (matched k)
  have fLeft : StrictMono (slotOrderKey left ∘ f) := by
    intro j k jk
    apply (blockPosition_lt_iff left).1
    simpa [f] using hu jk
  have fRight : StrictMono (slotOrderKey right ∘ f) := by
    intro j k jk
    apply (blockPosition_lt_iff right).1
    simpa only [sameLoc, Equiv.apply_symm_apply] using hv jk
  exact (le_commonOrderLength_of_strictMono f fLeft fRight).trans_eq
    (commonOrderLength_slotOrderKeys left right)

/-- Exact attainment: choosing an optimal common subsequence in each slot
gives actual strictly increasing matching positions of length the score. -/
theorem blockWord_same_label_match_score_attained (i a : ZMod p) (g : ℕ)
    (left right : SlotTemplate p b) :
    ∃ u v : Fin (templateScore left right) → Fin (b * p),
      StrictMono u ∧ StrictMono v ∧ ∀ k, blockWord i a g left (u k) = blockWord i a g right (v k) := by
  have inj : Function.Injective (slotOrderKey left) := by
    intro z z' same
    apply (blockPosition left).injective
    apply le_antisymm
    · exact le_of_not_gt fun gt => (lt_irrefl _)
        (same.symm ▸ (blockPosition_lt_iff left).1 gt)
    · exact le_of_not_gt fun gt => (lt_irrefl _)
        (same ▸ (blockPosition_lt_iff left).1 gt)
  obtain ⟨f, fl, fr⟩ := (commonOrderLength_slotOrderKeys left right) ▸
    exists_strictMono_commonOrderLength (slotOrderKey left) (slotOrderKey right) inj
  refine ⟨blockPosition left ∘ f, blockPosition right ∘ f, ?_, ?_, ?_⟩
  · exact fun _ _ h => (blockPosition_lt_iff left).2 (fl h)
  · exact fun _ _ h => (blockPosition_lt_iff right).2 (fr h)
  · intro k
    simp only [blockWord, Function.comp_apply, Equiv.symm_apply_apply]

end KiwiLean.R209
