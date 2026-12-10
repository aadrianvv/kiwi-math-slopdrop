module

public import KiwiLean.P3aPacking
public import KiwiLean.P3aCyclicCover
public import KiwiLean.P3aMixedNumerals
public import KiwiLean.P3aMixedAssembly
public import KiwiLean.P3aMultipliers

/-! Disjoint translates of the actual common mixed-radix set. -/

@[expose] public section
namespace KiwiLean.P3a

open Finset

private theorem no_simultaneous_active_of_unique {B : Finset ℕ} {T : Set ℕ} {L e : ℕ}
    (h0 : 0 ∈ B) (he : e ∈ B) (he0 : 0 < e)
    (hunique : ∀ j ≥ L, Subsingleton (NatCoverRep B T j)) :
    ∀ j, L ≤ j → ¬ (j ∈ T ∧ j+e ∈ T) := by
  intro j hj hboth
  let a : NatCoverRep B T (j+e) := ⟨0, h0, by omega, by simpa using hboth.2⟩
  let c : NatCoverRep B T (j+e) := ⟨e, he, by omega, by simpa using hboth.1⟩
  have h := congrArg Subtype.val ((hunique (j+e) (by omega)).elim a c)
  have h' : 0 = e := h
  omega

/-- A common exponent difference enforces the same sparse-pair constraint in
every slot after a cutoff dominating the finitely many slot cutoffs. -/
theorem exists_common_sparse_cutoff {ι : Type*} [Fintype ι] {B : Finset ℕ} {T : ι → Set ℕ}
    (h0 : 0 ∈ B) (hB : 2 ≤ B.card) (hcover : ∀ i, FiniteExcessCover B (T i)) :
    ∃ e L : ℕ, 0 < e ∧ ∀ i j, L ≤ j → ¬ (j ∈ T i ∧ j+e ∈ T i) := by
  classical
  have hex : (B.erase 0).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem h0]
    omega
  obtain ⟨e, he⟩ := hex
  obtain ⟨he0, heB⟩ := mem_erase.mp he
  choose cut hcut using fun i => (hcover i).2
  let L := ∑ i, cut i
  refine ⟨e, L, Nat.pos_of_ne_zero he0, fun i => ?_⟩
  have hle : cut i ≤ L := single_le_sum (f := cut) (fun _ _ => Nat.zero_le _) (mem_univ i)
  intro j hj
  exact no_simultaneous_active_of_unique h0 heB (Nat.pos_of_ne_zero he0) (hcut i) j (hle.trans hj)

section Mixed

variable {ι : Type*} [Fintype ι]

/-- The finite recode sums give the positional expansion needed for difference packing. -/
theorem hasSparseDigits_of_mem_mixedSet {b : ℕ} {q : ι → ℕ} {T : ι → Set ℕ}
    (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ i, 1 < q i) {a : ℕ}
    (ha : a ∈ mixedSet (mixNumerals R hb hq) (fun i => digitSet (q i) (T i))) :
    HasSparseDigits b q R.place T a := by
  let mix := mixNumerals R hb hq
  let xs := mix.symm a
  let ys := fun i => baseStream (hq i) (xs i)
  refine ⟨fun i j => (ys i).val j, commonCutoff ys,
    fun i j => ⟨(ys i).property.1 j, ha i j⟩, ?_⟩
  exact (mix.apply_symm_apply a).symm.trans
    (mixNumerals_eq_columns R hb hq xs (fun i _ hj => above_commonCutoff ys i hj))

/-- The mixed-radix set built from finite-excess slot covers admits any finite
number of disjoint translates in the convention of the count multiplier. -/
theorem exists_disjoint_mixedSet_translates {b : ℕ} {q : ι → ℕ} {T : ι → Set ℕ}
    {B : Finset ℕ} (R : RadixCoding q b) (hb : 1 < b) (hq : ∀ i, 1 < q i)
    (hB0 : 0 ∈ B) (hB : 2 ≤ B.card) (hcover : ∀ i, FiniteExcessCover B (T i))
    (m : ℕ) :
    ∃ s : Fin m → ℕ, Pairwise (fun i j =>
      Disjoint (translate (mixedSet (mixNumerals R hb hq) (fun i => digitSet (q i) (T i))) (s i))
        (translate (mixedSet (mixNumerals R hb hq) (fun i => digitSet (q i) (T i))) (s j))) := by
  classical
  let mix := mixNumerals R hb hq
  obtain ⟨e,L,he,hno⟩ := exists_common_sparse_cutoff hB0 hB hcover
  have hprod : b = ∏ i, q i := by simpa using (Fintype.card_congr R.pack).symm
  have hA : (mixedSet mix (fun i => digitSet (q i) (T i))).Nonempty := by
    refine ⟨mix (fun _ => 0), ?_⟩
    intro i
    change mix.symm (mix (fun _ => 0)) i ∈ digitSet (q i) (T i)
    rw [Equiv.symm_apply_apply]
    intro j _
    simp [baseDigit, Nat.digits_zero]
  exact exists_disjoint_sparse_digit_translates hb hprod hq he hno hA
    (fun _ ha => hasSparseDigits_of_mem_mixedSet R hb hq ha) m

end Mixed

#print axioms exists_common_sparse_cutoff
#print axioms hasSparseDigits_of_mem_mixedSet
#print axioms exists_disjoint_mixedSet_translates

end KiwiLean.P3a
