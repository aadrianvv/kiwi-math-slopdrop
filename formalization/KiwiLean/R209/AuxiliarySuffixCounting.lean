import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# R209: bad-suffix counting for finite auxiliary existence

When a good word is extended by one letter, a new bad interval must end
at that letter. For a fixed witness in a suffix of length m, the h right
endpoints are recoverable from the left endpoints, so at most q^(m-h)
suffixes realize the witness. This is an alternative finite existence
route for §3, not the deterministic construction in the manuscript.
-/

namespace KiwiLean.R209

/-- A word on q symbols with n positions. -/
abbrev AuxWord (q n : ℕ) := Fin n → Fin q

/-- For m>0 this is the exact ceiling of m/p², as a natural number. -/
def auxWitnessSize (p m : ℕ) : ℕ := (m - 1) / p ^ 2 + 1

theorem auxWitnessSize_le_length {p m : ℕ} (positive : 0 < m) : auxWitnessSize p m ≤ m := by
  unfold auxWitnessSize
  have := Nat.div_le_self (m - 1) (p ^ 2)
  omega

theorem length_le_auxWitnessSize_mul {p m : ℕ} (hp : 0 < p ^ 2) (positive : 0 < m) :
    m ≤ auxWitnessSize p m * p ^ 2 := by
  have remSmall := Nat.mod_lt (m - 1) hp
  have divMod := Nat.mod_add_div (m - 1) (p ^ 2)
  unfold auxWitnessSize
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((m - 1) / p ^ 2)]
  omega

theorem auxWitnessSize_le_of_mul_ge {p m k : ℕ} (positive : 0 < m)
    (enough : m ≤ k * p ^ 2) : auxWitnessSize p m ≤ k := by
  unfold auxWitnessSize
  by_contra! tooShort
  have atMost : k ≤ (m - 1) / p ^ 2 := by omega
  have bound := (Nat.mul_le_mul_right (p ^ 2) atMost).trans (Nat.div_mul_le_self (m - 1) (p ^ 2))
  omega

/-- A substring with zero-based starting position. -/
def auxSlice {q n : ℕ} (word : AuxWord q n) (start len : ℕ) (fits : start + len ≤ n) : AuxWord q len :=
  fun i => word ⟨start + i.val, by have := i.isLt; omega⟩

theorem auxSlice_slice {q n : ℕ} (word : AuxWord q n) {outer len start count : ℕ}
    (outerFits : outer + len ≤ n) (innerFits : start + count ≤ len) :
    auxSlice (auxSlice word outer len outerFits) start count innerFits =
      auxSlice word (outer + start) count (by omega) := by
  funext i
  simp only [auxSlice]
  congr 1
  apply Fin.ext
  exact (Nat.add_assoc _ _ _).symm

/-- Pair left and right vertices by their sorted positions. -/
def auxOrderMatched {m q : ℕ} (word : AuxWord q m)
    (left right : Finset (Fin m)) (h : ℕ) : Prop :=
  ∃ hl : left.card = h, ∃ hr : right.card = h, ∀ i : Fin h,
    word (left.orderEmbOfFin hl i) = word (right.orderEmbOfFin hr i)

/-- Words realizing one fixed endpoint-pair shape. -/
noncomputable def auxMatchedWords {m : ℕ} (q : ℕ) (left right : Finset (Fin m)) (h : ℕ) :
    Finset (AuxWord q m) := by
  classical
  exact Finset.univ.filter fun word => auxOrderMatched word left right h

/-- For fixed disjoint endpoint sets, remembering only letters outside
the right endpoints suffices to reconstruct the whole word. -/
theorem auxOrderMatched_card_le {m q h : ℕ} (left right : Finset (Fin m))
    (rightSize : right.card = h) (disjoint : Disjoint left right) :
    (auxMatchedWords q left right h).card ≤ q ^ (m - h) := by
  classical
  unfold auxMatchedWords
  let free := Finset.univ \ right
  let forget (word : AuxWord q m) (i : free) : Fin q := word i
  have injectiveOn : Set.InjOn forget ↑((Finset.univ : Finset (AuxWord q m)).filter
      (fun word => auxOrderMatched word left right h)) := by
    intro u hu v hv same
    obtain ⟨ls, rs, uMatched⟩ := (Finset.mem_filter.1 hu).2
    obtain ⟨ls', rs', vMatched⟩ := (Finset.mem_filter.1 hv).2
    have vMatched' : ∀ j : Fin h, v (left.orderEmbOfFin ls j) = v (right.orderEmbOfFin rs j) := vMatched
    funext i
    by_cases used : i ∈ right
    · let j := (right.orderIsoOfFin rs).symm ⟨i, used⟩
      have here : right.orderEmbOfFin rs j = i :=
        congrArg Subtype.val ((right.orderIsoOfFin rs).apply_symm_apply ⟨i, used⟩)
      have leftAllowed : left.orderEmbOfFin ls j ∈ free := Finset.mem_sdiff.2
        ⟨Finset.mem_univ _, fun other => Finset.disjoint_left.1 disjoint
          (left.orderEmbOfFin_mem ls j) other⟩
      have sameLeft : u (left.orderEmbOfFin ls j) = v (left.orderEmbOfFin ls j) :=
        congrFun same ⟨_, leftAllowed⟩
      rw [← here, ← uMatched j, ← vMatched' j]
      exact sameLeft
    · exact congrFun same ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, used⟩⟩
  have bound := Finset.card_le_card_of_injOn forget
    (t := (Finset.univ : Finset (free → Fin q))) (fun _ _ => Finset.mem_univ _) injectiveOn
  have freeSize : Fintype.card free = m - h := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ right),
      Finset.card_univ, Fintype.card_fin, rightSize]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, freeSize] using bound

/-- A cut and both endpoint sets, before testing for equal letters. -/
abbrev AuxCutWitness (m : ℕ) := Fin m × (Finset (Fin m) × Finset (Fin m))

/-- The finite list of all adjacent witness shapes of size h in a word of
length m, including only legitimate split positions. -/
def auxCutWitnesses (m h : ℕ) : Finset (AuxCutWitness m) := by
  classical
  exact (Finset.univ.product (((Finset.univ : Finset (Fin m)).powersetCard h).product
      ((Finset.univ : Finset (Fin m)).powersetCard h))).filter
    (fun x => 0 < x.1.val ∧ (∀ i ∈ x.2.1, i < x.1) ∧ (∀ i ∈ x.2.2, x.1 ≤ i))

theorem mem_auxCutWitnesses {m h : ℕ} {x : AuxCutWitness m} :
    x ∈ auxCutWitnesses m h ↔
      x.2.1.card = h ∧ x.2.2.card = h ∧ 0 < x.1.val ∧
        (∀ i ∈ x.2.1, i < x.1) ∧ (∀ i ∈ x.2.2, x.1 ≤ i) := by
  classical
  simp [auxCutWitnesses, Finset.mem_powersetCard, and_assoc]

theorem auxCutWitnesses_card_le (m h : ℕ) :
    (auxCutWitnesses m h).card ≤ m * (m.choose h) ^ 2 := by
  classical
  unfold auxCutWitnesses
  apply (Finset.card_filter_le _ _).trans_eq
  let s := (Finset.univ : Finset (Fin m)).powersetCard h
  have productCard : (s.product s).card = s.card * s.card := Finset.card_product s s
  have allCard : ((Finset.univ : Finset (Fin m)).product (s.product s)).card =
      (Finset.univ : Finset (Fin m)).card * (s.product s).card := Finset.card_product _ _
  rw [allCard, productCard]
  simp only [s, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, pow_two]

/-- The suffixes that have a bad adjacent comparison across a whole-suffix
cut (their interval endpoints, unlike their cut, are fixed). -/
noncomputable def auxBadCellWords (p q m : ℕ) : Finset (AuxWord q m) := by
  classical
  exact (auxCutWitnesses m (auxWitnessSize p m)).biUnion fun x =>
    auxMatchedWords q x.2.1 x.2.2 (auxWitnessSize p m)

theorem mem_auxBadCellWords {p q m : ℕ} {word : AuxWord q m} :
    word ∈ auxBadCellWords p q m ↔
      ∃ x ∈ auxCutWitnesses m (auxWitnessSize p m),
        auxOrderMatched word x.2.1 x.2.2 (auxWitnessSize p m) := by
  classical
  simp [auxBadCellWords, auxMatchedWords]

theorem auxBadCellWords_len_ge_two {p q m : ℕ} {word : AuxWord q m}
    (bad : word ∈ auxBadCellWords p q m) : 2 ≤ m := by
  obtain ⟨x, hx, _⟩ := mem_auxBadCellWords.1 bad
  have positive := (mem_auxCutWitnesses.1 hx).2.2.1
  have room := x.1.isLt
  omega

/-- Union-count all cuts and endpoint shapes after the exact fixed-shape
compression. -/
theorem auxBadCellWords_card_le (p q m : ℕ) :
    (auxBadCellWords p q m).card ≤
      m * (m.choose (auxWitnessSize p m)) ^ 2 * q ^ (m - auxWitnessSize p m) := by
  classical
  let h := auxWitnessSize p m
  calc
    (auxBadCellWords p q m).card ≤ ∑ x ∈ auxCutWitnesses m h,
        (auxMatchedWords q x.2.1 x.2.2 h).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ auxCutWitnesses m h, q ^ (m - h) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨_, rightSize, _, leftBound, rightBound⟩ := mem_auxCutWitnesses.1 hx
      apply auxOrderMatched_card_le _ _ rightSize
      apply Finset.disjoint_left.2
      intro i left right
      exact (leftBound i left).not_ge (rightBound i right)
    _ = (auxCutWitnesses m h).card * q ^ (m - h) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (auxCutWitnesses_card_le m h)

/-- No interval has an internal cut with h matched pairs, where h is the
ceiling for that interval's total length. -/
def AuxGood (p : ℕ) {q n : ℕ} (word : AuxWord q n) : Prop :=
  ∀ (start len : ℕ) (fits : start + len ≤ n),
    auxSlice word start len fits ∉ auxBadCellWords p q len

noncomputable def auxGoodWords (p q n : ℕ) : Finset (AuxWord q n) := by
  classical
  exact Finset.univ.filter (AuxGood p)

theorem mem_auxGoodWords {p q n : ℕ} {w : AuxWord q n} :
    w ∈ auxGoodWords p q n ↔ AuxGood p w := by
  classical
  simp [auxGoodWords]

theorem auxGood_substring {p q n : ℕ} {w : AuxWord q n} (good : AuxGood p w)
    (start len : ℕ) (fits : start + len ≤ n) : AuxGood p (auxSlice w start len fits) := by
  intro i m inside
  rw [auxSlice_slice]
  exact good (start + i) m (by omega)

theorem auxGoodWords_card_zero (p q : ℕ) : (auxGoodWords p q 0).card = 1 := by
  classical
  have all : auxGoodWords p q 0 = Finset.univ := by
    ext w
    rw [mem_auxGoodWords]
    simp only [Finset.mem_univ, iff_true]
    intro start len fits bad
    have length := auxBadCellWords_len_ge_two bad
    omega
  rw [all, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]

private theorem auxPrefix_slice {q n k : ℕ} (w : AuxWord q (n + 1)) (fits : k ≤ n) :
    auxSlice (auxSlice w 0 n (by omega)) 0 k (by omega) = auxSlice w 0 k (by omega) := by
  rw [auxSlice_slice]

/-- Words of length n+1 whose length-n prefix is good. -/
noncomputable def auxGoodPrefixExtensions (p q n : ℕ) : Finset (AuxWord q (n + 1)) := by
  classical
  exact Finset.univ.filter fun w => AuxGood p (auxSlice w 0 n (by omega))

private def auxPrefixEquiv (q n : ℕ) : AuxWord q (n + 1) ≃ (AuxWord q n × Fin q) where
  toFun w := (auxSlice w 0 n (by omega), w (Fin.last n))
  invFun data := Fin.lastCases data.2 data.1
  left_inv := by
    intro w
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        simp only [Fin.lastCases_castSucc, auxSlice]
        congr 1
        exact Fin.ext (Nat.zero_add _)
  right_inv := by
    intro data
    refine Prod.ext ?_ ?_
    · funext i
      have castEq : (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin (n + 1)) = i.castSucc :=
        Fin.ext (Nat.zero_add _)
      simp only [auxSlice, castEq, Fin.lastCases_castSucc]
    · change Fin.lastCases data.2 data.1 (Fin.last n) = data.2
      simp

theorem auxGoodPrefixExtensions_card (p q n : ℕ) :
    (auxGoodPrefixExtensions p q n).card = (auxGoodWords p q n).card * q := by
  classical
  calc
    (auxGoodPrefixExtensions p q n).card =
        ((auxGoodWords p q n).product (Finset.univ : Finset (Fin q))).card := by
      apply Finset.card_equiv (auxPrefixEquiv q n)
      intro w
      simp [auxGoodPrefixExtensions, auxPrefixEquiv, mem_auxGoodWords]
    _ = _ := (Finset.card_product _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- A word with a good part of length n-m followed by a bad suffix cell. -/
noncomputable def auxNewBadSuffix (p q n m : ℕ) (bound : m ≤ n) : Finset (AuxWord q n) := by
  classical
  exact Finset.univ.filter fun w =>
    auxSlice w 0 (n - m) (by omega) ∈ auxGoodWords p q (n - m) ∧
    auxSlice w (n - m) m (by omega) ∈ auxBadCellWords p q m

theorem auxNewBadSuffix_card_le (p q n m : ℕ) (bound : m ≤ n) :
    (auxNewBadSuffix p q n m bound).card ≤
      (auxGoodWords p q (n - m)).card *
        (m * (m.choose (auxWitnessSize p m)) ^ 2 * q ^ (m - auxWitnessSize p m)) := by
  classical
  let split (w : AuxWord q n) :=
    (auxSlice w 0 (n - m) (by omega), auxSlice w (n - m) m (by omega))
  have cardPairs : (auxNewBadSuffix p q n m bound).card ≤
      ((auxGoodWords p q (n - m)).product (auxBadCellWords p q m)).card := by
    apply Finset.card_le_card_of_injOn split
    · intro w hw
      exact Finset.mem_product.2 (Finset.mem_filter.1 hw).2
    · intro u _ v _ same
      have samePrefix := congrArg Prod.fst same
      have sameSuffix := congrArg Prod.snd same
      funext i
      by_cases before : i.val < n - m
      · have eqAt := congrFun samePrefix ⟨i.val, before⟩
        have here : (⟨0 + i.val, by omega⟩ : Fin n) = i := Fin.ext (Nat.zero_add _)
        change u ⟨0 + i.val, _⟩ = v ⟨0 + i.val, _⟩ at eqAt
        simpa only [here] using eqAt
      · let j : Fin m := ⟨i.val - (n - m), by have := i.isLt; omega⟩
        have here : (⟨n - m + j.val, by have := j.isLt; omega⟩ : Fin n) = i := Fin.ext (by
          change n - m + (i.val - (n - m)) = i.val
          omega)
        have eqAt := congrFun sameSuffix j
        change u ⟨n - m + j.val, _⟩ = v ⟨n - m + j.val, _⟩ at eqAt
        simpa only [here] using eqAt
  exact cardPairs.trans ((Finset.card_product _ _).trans_le
    (Nat.mul_le_mul_left _ (auxBadCellWords_card_le p q m)))

/-- Finite recurrence: every bad extension of a good prefix is charged
to a suffix witness, with all suffix lengths counted exactly once. -/
theorem auxGoodWords_count_recurrence (p q n : ℕ) :
    (auxGoodWords p q n).card * q ≤ (auxGoodWords p q (n + 1)).card +
      ∑ i : Fin n, (auxGoodWords p q (n + 1 - (i.val + 2))).card *
        ((i.val + 2) * ((i.val + 2).choose (auxWitnessSize p (i.val + 2))) ^ 2 *
          q ^ ((i.val + 2) - auxWitnessSize p (i.val + 2))) := by
  classical
  let all := auxGoodPrefixExtensions p q n
  let good := auxGoodWords p q (n + 1)
  let badClasses (i : Fin n) := auxNewBadSuffix p q (n + 1) (i.val + 2) (by have := i.isLt; omega)
  have everyGood : good ⊆ all := by
    intro w hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, auxGood_substring (mem_auxGoodWords.1 hw) 0 n (by omega)⟩
  have covered : all \ good ⊆ Finset.univ.biUnion badClasses := by
    intro w hw
    obtain ⟨hasGoodPrefix, notGood⟩ := Finset.mem_sdiff.1 hw
    have goodPrefix : AuxGood p (auxSlice w 0 n (by omega)) := (Finset.mem_filter.1 hasGoodPrefix).2
    have fails : ¬ AuxGood p w := fun h => notGood (mem_auxGoodWords.2 h)
    unfold AuxGood at fails
    push Not at fails
    obtain ⟨start, m, fits, bad⟩ := fails
    have atEnd : start + m = n + 1 := by
      by_contra notLast
      have within : start + m ≤ n := by omega
      apply goodPrefix start m within
      rw [auxSlice_slice]
      have sameSlice : auxSlice w (0 + start) m (by omega) = auxSlice w start m fits := by
        funext i
        apply congrArg w
        exact Fin.ext (congrArg (fun loc => loc + i.val) (Nat.zero_add start))
      rwa [sameSlice]
    have mLower : 2 ≤ m := auxBadCellWords_len_ge_two bad
    have mUpper : m ≤ n + 1 := by omega
    have partEq : n + 1 - m = start := by omega
    let i : Fin n := ⟨m - 2, by omega⟩
    have iLen : i.val + 2 = m := by change m - 2 + 2 = m; omega
    have beforeGood : AuxGood p (auxSlice w 0 (n + 1 - m) (by omega)) := by
      have within : n + 1 - m ≤ n := by omega
      simpa only [auxPrefix_slice w within] using
        auxGood_substring goodPrefix 0 (n + 1 - m) (by omega)
    have membershipAtLength (len : ℕ) (lenBound : len ≤ n + 1) (equal : len = m) :
        w ∈ auxNewBadSuffix p q (n + 1) len lenBound := by
      subst len
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_auxGoodWords.2 beforeGood, ?_⟩
      have sameSlice : auxSlice w (n + 1 - m) m (by omega) = auxSlice w start m fits := by
        funext k
        apply congrArg w
        exact Fin.ext (congrArg (fun loc => loc + k.val) partEq)
      rw [sameSlice]
      exact bad
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, membershipAtLength _ _ iLen⟩
  calc
    (auxGoodWords p q n).card * q = all.card := (auxGoodPrefixExtensions_card p q n).symm
    _ = good.card + (all \ good).card :=
      (Finset.card_sdiff_add_card_eq_card everyGood).symm.trans (Nat.add_comm _ _)
    _ ≤ good.card + (Finset.univ.biUnion badClasses).card :=
      Nat.add_le_add_left (Finset.card_le_card covered) _
    _ ≤ good.card + ∑ i : Fin n, (badClasses i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum (fun i _ => auxNewBadSuffix_card_le p q _ _ (by have := i.isLt; omega))

end KiwiLean.R209
