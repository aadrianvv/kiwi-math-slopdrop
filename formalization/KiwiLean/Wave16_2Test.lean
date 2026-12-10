module

public import KiwiLean.Wave16_2Criterion

@[expose] public section
namespace KiwiLean.Wave16_2

/-- At each nontrivial proper divisor, one shorter reversal splits a residue
class of the positions numbered by successive powers of the commutator. -/
def dividerTest (n m k : ℕ) [NeZero n] : Prop :=
  let label := fun i : Fin n => (comm n m k ^ i.val) 0
  ∀ c : ℕ, c ∣ n → 1 < c → c < n →
    ∃ i j : Fin n, i.val ≡ j.val [MOD c] ∧
      ∃ s ∈ ({k,m} : Finset ℕ), ∃ a b : Fin n,
        label a = rev n s (label i) ∧ label b = rev n s (label j) ∧ ¬ a.val ≡ b.val [MOD c]

private theorem split_iff {n : ℕ} (e : Fin n ≃ Fin n) (c : ℕ) (x y : Fin n) :
    (∃ a b : Fin n, e a=x ∧ e b=y ∧ ¬ a.val ≡ b.val [MOD c]) ↔
      ¬ (e.symm x).val ≡ (e.symm y).val [MOD c] := by
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    simpa using h
  · intro h
    exact ⟨_,_,e.apply_symm_apply _,e.apply_symm_apply _,h⟩

theorem dividerTest_iff {n m k : ℕ} [NeZero n] (hcy : (comm n m k).IsCycleOn Set.univ) :
    dividerTest n m k ↔ positionTest hcy := by
  unfold dividerTest positionTest congruentPositions
  simp only [← cyclePositions_apply hcy, Finset.mem_insert, Finset.mem_singleton, split_iff]
  aesop

/-- The test uses only the three lengths, congruences and evaluations of the
explicit reversals and their commutator. -/
def arithmeticPositionTest (n m k : ℕ) [NeZero n] : Prop :=
  Nat.Coprime (n-m) (n-k) ∧ oddGenerator n m k ∧
    ((n ≤ m+k ∧ (Odd n ∨ Odd (m+k-n))) ∨
     (m+k+1=n ∧ Odd n ∧ dividerTest n m k))

theorem passes_iff_arithmeticPositionTest {n m k : ℕ} [NeZero n] (hk : 2≤k) (hkm : k<m) :
    passes (n:=n) m k ↔ arithmeticPositionTest n m k := by
  constructor
  · rintro ⟨hc,ho,h | ⟨ht,hn,hcy,hpos⟩⟩
    · exact ⟨hc,ho,.inl h⟩
    · exact ⟨hc,ho,.inr ⟨ht,hn,(dividerTest_iff hcy).mpr hpos⟩⟩
  · rintro ⟨hc,ho,h | ⟨ht,hn,hpos⟩⟩
    · exact ⟨hc,ho,.inl h⟩
    · let hcy := boundary_comm_isCycleOn hk hkm ht hn hc
      exact ⟨hc,ho,.inr ⟨ht,hn,hcy,(dividerTest_iff hcy).mp hpos⟩⟩

#print axioms passes_iff_arithmeticPositionTest
end KiwiLean.Wave16_2
