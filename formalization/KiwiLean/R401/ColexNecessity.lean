module

public import KiwiLean.R401.ColexCompression
public import KiwiLean.R401.FreeVariableHilbert

@[expose] public section

/-!
# R401 §§3–5: the colex lower bound, conditional on ordinary Macaulay

Use the actual normalized positive-drop certificate supplied by the
generic pencil. The q-th high term of the actual colex list preserves
the total high count, while decreasing every low count. The two
changes improve the gain and cannot increase the cost. For a
non-drop use the empty prefix, exactly as in the source.

The theorem assumes the separately identified ordinary homogeneous
quotient Macaulay growth law. It proves the lower-bound necessity,
not the upper interval or its realizations.
-/

namespace KiwiLean.R401.ColexNecessity

open scoped BigOperators
open Module
open ColexShadow Monomial ColexCompression ColexCompressionCapacity
open PencilNecessity PencilMacaulayReduction FreeVariableHilbert

noncomputable section

private theorem split_sum_Icc (f : ℕ → ℕ) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    (∑ l ∈ Finset.Icc a c, f l) =
      (∑ l ∈ Finset.Icc a b, f l) + (∑ l ∈ Finset.Icc (b+1) c, f l) := by
  have partition : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b+1) c := by
    ext l
    simp only [Finset.mem_union,Finset.mem_Icc]
    omega
  have separated : Disjoint (Finset.Icc a b) (Finset.Icc (b+1) c) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    rw [Finset.mem_Icc] at hl hr
    omega
  rw [partition,Finset.sum_union separated]

/-- For the source's positive-drop certificate, produce the real
degree-(d-i) prefix in a sufficiently large alphabet. Feasibility
and gain are in their subtraction-free forms. -/
theorem exists_prefix_of_positive_certificate {i j d n δ : ℕ}
    (before : i < j) (half : 2*j ≤ d) (positive : 0 < δ)
    (C : NumericalCertificate i j d n δ) :
    ∃ M, M ≤ Fintype.card (Monomial (n+1) (d-i)) ∧
      let A := initialPrefix (n+1) (d-i) M
      M+(lowerShadowFinset i A).card ≤ n ∧
        δ+(lowerShadowFinset j A).card+(lowerShadowFinset (d-j) A).card ≤
          M+(lowerShadowFinset i A).card := by
  classical
  let D := d-i
  let m := d-j+1
  let x := C.x
  have mPos : 0 < m := by dsimp [m]; omega
  have mD : m ≤ D := by dsimp [m,D]; omega
  have jBefore : j < m := by dsimp [m]; omega
  have iD : i ≤ D := by dsimp [D]; omega
  have jD : j ≤ D := jBefore.le.trans mD
  have djD : d-j ≤ D := by dsimp [D]; omega
  have xmSmall : x m ≤ n := by
    have included : m ∈ Finset.Icc 0 D := Finset.mem_Icc.mpr ⟨Nat.zero_le _,mD⟩
    have oneTerm : x m ≤ ∑ l ∈ Finset.Icc 0 D, x l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) included
    have cost := C.cost
    change (∑ l ∈ Finset.Icc 0 D, x l) + (∑ l ∈ Finset.Icc 0 i, x l) ≤ n at cost
    omega
  have room : x m < Fintype.card (Monomial n m) :=
    (Nat.lt_succ_of_le xmSmall).trans_le (letters_le_card_monomials n mPos)
  have Qpos : 0 < ∑ l ∈ Finset.Icc m D, x l := by
    have g := C.gain
    change δ + (∑ l ∈ Finset.Icc (i+1) j, x l) ≤ ∑ l ∈ Finset.Icc m D, x l at g
    omega
  obtain ⟨P⟩ := exists_compressedPrefix mPos mD x C.normalized room C.grows Qpos
  let M := position P.cutoff + 1
  let A := cutoffPrefix P.cutoff
  let w := weightCount A
  have fits : M ≤ Fintype.card (Monomial (n+1) D) :=
    ((enumeration (n+1) D).symm P.cutoff).isLt
  have cardA : A.card = M := card_initialPrefix fits
  have total : (∑ l ∈ Finset.Icc 0 D, w l) = M := by
    have count := card_high_eq_sum_weightCount A 0
    simpa only [Nat.zero_le,Finset.filter_true,cardA,w] using count.symm
  have shadows (r : ℕ) (rD : r ≤ D) :
      (lowerShadowFinset r A).card = ∑ l ∈ Finset.Icc 0 r, w l := by
    rw [shadow_card_eq_sum_weight_counts rD A (initialPrefix_lower _ _ _),
      Nat.range_succ_eq_Icc_zero]
    rfl
  have high : (∑ l ∈ Finset.Icc m D, w l) = ∑ l ∈ Finset.Icc m D, x l := P.high
  have mass : (∑ l ∈ Finset.Icc 0 (d-j), w l) + (∑ l ∈ Finset.Icc m D, x l) = M := by
    rw [← high]
    exact (split_sum_Icc w (Nat.zero_le (d-j)) djD).symm.trans total
  have total_le : M ≤ ∑ l ∈ Finset.Icc 0 D, x l := by
    rw [split_sum_Icc x (Nat.zero_le (d-j)) djD,← mass]
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro k hk
    exact P.low k ((Finset.mem_Icc.mp hk).2.trans (Nat.le_succ _))
  have iCount : (∑ l ∈ Finset.Icc 0 i, w l) ≤ ∑ l ∈ Finset.Icc 0 i, x l := by
    apply Finset.sum_le_sum
    intro k hk
    exact P.low k ((Finset.mem_Icc.mp hk).2.trans ((before.trans jBefore).le))
  have gainLow : (∑ l ∈ Finset.Icc (i+1) j, w l) ≤ ∑ l ∈ Finset.Icc (i+1) j, x l := by
    apply Finset.sum_le_sum
    intro k hk
    exact P.low k ((Finset.mem_Icc.mp hk).2.trans jBefore.le)
  refine ⟨M,fits,?_⟩
  change M+(lowerShadowFinset i A).card ≤ n ∧
    δ+(lowerShadowFinset j A).card+(lowerShadowFinset (d-j) A).card ≤
      M+(lowerShadowFinset i A).card
  rw [shadows i iD,shadows j jD,shadows (d-j) djD]
  refine ⟨(Nat.add_le_add total_le iCount).trans C.cost,?_⟩
  have gain := C.gain
  change δ + (∑ l ∈ Finset.Icc (i+1) j, x l) ≤ ∑ l ∈ Finset.Icc m D, x l at gain
  rw [split_sum_Icc w (Nat.zero_le i) before.le]
  omega

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- The exact colex lower-bound direction of R401. Ordinary Macaulay is
the only retained Hilbert-growth premise. For every admissible graded
source, one actual feasible prefix gives a realized candidate no
larger than its h_j, with the same n=h_i. -/
theorem exists_feasible_prefix_below_entry (growth : MacaulayHilbertGrowth K)
    {d : ℕ} (S : GradedSource K A d) (aboveTop : S.piece (d+1) = ⊥)
    {i j : ℕ} (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (char : GoodCharacteristic K d) :
    let n := finrank K (S.piece i)
    ∃ M, M ≤ Fintype.card (Monomial (n+1) (d-i)) ∧
      let P := initialPrefix (n+1) (d-i) M
      M+(lowerShadowFinset i P).card ≤ n ∧
        (lowerShadowFinset j P).card+(lowerShadowFinset (d-j) P).card+
          (n-M-(lowerShadowFinset i P).card) ≤ finrank K (S.piece j) := by
  intro n
  by_cases drop : finrank K (S.piece j) < n
  · obtain ⟨C⟩ := exists_numerical_certificate_of_hilbertGrowth growth S aboveTop iPos before half char drop
    have positive : 0 < n-finrank K (S.piece j) := by omega
    obtain ⟨M,fits,feasible,gain⟩ := exists_prefix_of_positive_certificate before half positive C
    let P := initialPrefix (n+1) (d-i) M
    change M+(lowerShadowFinset i P).card ≤ n at feasible
    change (n-finrank K (S.piece j))+(lowerShadowFinset j P).card+
      (lowerShadowFinset (d-j) P).card ≤ M+(lowerShadowFinset i P).card at gain
    refine ⟨M,fits,feasible,?_⟩
    change (lowerShadowFinset j P).card+(lowerShadowFinset (d-j) P).card+
      (n-M-(lowerShadowFinset i P).card) ≤ finrank K (S.piece j)
    omega
  · refine ⟨0,Nat.zero_le _,?_⟩
    have nil : initialPrefix (n+1) (d-i) 0 = ∅ := by
      ext w
      simp [mem_initialPrefix]
    have emptyShadow (l : ℕ) :
        lowerShadowFinset l (∅ : Finset (Monomial (n+1) (d-i))) = ∅ := by
      ext w
      simp [mem_lowerShadowFinset,lowerShadow]
    simp only [nil,emptyShadow,Finset.card_empty,add_zero,zero_add,Nat.sub_zero]
    exact ⟨Nat.zero_le _, Nat.le_of_not_gt drop⟩

end

end KiwiLean.R401.ColexNecessity
