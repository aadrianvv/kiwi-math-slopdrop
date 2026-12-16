import KiwiLean.R209.TemplateBlocks

/-!
# R209: the literal tagged concatenation

Compose the length-b*p blocks along a supplied label word and template
word. Here b is p/t as in §5, not a separately assumed parameter.
-/

namespace KiwiLean.R209

/-- The recursive labels of §5, before a template is chosen. -/
structure BlockLabel (p t : ℕ) where
  index : ZMod p
  primaryValue : ZMod p
  group : Fin t

variable {p t N : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Every group in the label alphabet fits in the chosen field. -/
theorem BlockLabel.group_fits (label : BlockLabel p t) :
    (label.group.val + 1) * (p / t) ≤ p := by
  calc
    (label.group.val + 1) * (p / t) ≤ t * (p / t) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt label.group.isLt)
    _ = (p / t) * t := Nat.mul_comm _ _
    _ ≤ p := Nat.div_mul_le_self _ _

/-- The block label position, read by quotient. -/
def wordBlockNumber {n length : ℕ} (position : Fin (n * length)) : Fin n :=
  (finProdFinEquiv.symm position).1

/-- The within-block position, read by remainder. -/
def wordBlockOffset {n length : ℕ} (position : Fin (n * length)) : Fin length :=
  (finProdFinEquiv.symm position).2

@[simp] theorem wordBlockNumber_val {n length : ℕ} (position : Fin (n * length)) :
    (wordBlockNumber position).val = position.val / length := rfl

@[simp] theorem wordBlockOffset_val {n length : ℕ} (position : Fin (n * length)) :
    (wordBlockOffset position).val = position.val % length := rfl

/-- A parity tag, as a two-element alphabet. -/
def blockParity {n : ℕ} (j : Fin n) : Fin 2 :=
  ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The exact length-N*b*p untruncated word, tagged with the block parity. -/
def taggedWord (labels : Fin N → BlockLabel p t) (templates : Fin N → SlotTemplate p (p / t))
    (position : Fin (N * (p / t * p))) : Fin 2 × Letter (ZMod p) :=
  let j := wordBlockNumber position
  let label := labels j
  (blockParity j, blockWord label.index label.primaryValue label.group.val
    (templates j) (wordBlockOffset position))

@[simp] theorem taggedWord_at_pair (labels : Fin N → BlockLabel p t)
    (templates : Fin N → SlotTemplate p (p / t)) (j : Fin N) (k : Fin (p / t * p)) :
    taggedWord labels templates (finProdFinEquiv (j, k)) =
      (blockParity j, blockWord (labels j).index (labels j).primaryValue
        (labels j).group.val (templates j) k) := by
  simp [taggedWord, wordBlockNumber, wordBlockOffset]

@[simp] theorem taggedWord_tag_val (labels : Fin N → BlockLabel p t)
    (templates : Fin N → SlotTemplate p (p / t)) (position : Fin (N * (p / t * p))) :
    (taggedWord labels templates position).1.val = position.val / (p / t * p) % 2 := rfl

/-- Take the requested prefix after assembling full equal-length blocks. -/
def taggedPrefix (labels : Fin N → BlockLabel p t) (templates : Fin N → SlotTemplate p (p / t))
    {n : ℕ} (enough : n ≤ N * (p / t * p)) (position : Fin n) : Fin 2 × Letter (ZMod p) :=
  taggedWord labels templates ⟨position.val, position.isLt.trans_le enough⟩

/-- The tagged alphabet has the stated size, regardless of which letters
actually occur in the word. -/
theorem card_taggedAlphabet : Fintype.card (Fin 2 × Letter (ZMod p)) = 2 * p ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

end KiwiLean.R209
