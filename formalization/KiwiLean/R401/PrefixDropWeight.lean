module

public import KiwiLean.R401.ColexTailBlock
public import KiwiLean.R401.LowerInterval
public import KiwiLean.R401.TailBlockSign

@[expose] public section

/-!
# R401 §6: the additive drop on a consecutive colex window

The signed increment is +1 at a high weight, −1 at a low weight,
and zero otherwise. Counting finite subsets makes the additivity
exact. In a single tail block the already checked weight bijection
converts both counts to the source's reflected integer intervals.
-/

namespace KiwiLean.R401.PrefixDropWeight

open ColexShadow Monomial ColexTailBlock LowerInterval TailBlockSign

noncomputable section

variable {v d i j : ℕ}

/-- The terms between two prefix lengths, including the term at
position a and excluding the one at position b. -/
def cutTerms (v D a b : ℕ) : Finset (Monomial v D) :=
  (initialPrefix v D b).filter (fun w => a ≤ position w)

theorem mem_cutTerms {D a b : ℕ} (w : Monomial v D) :
    w ∈ cutTerms v D a b ↔ a ≤ position w ∧ position w < b := by
  simp only [cutTerms,Finset.mem_filter,mem_initialPrefix,and_comm]

/-- The signed contribution to the source's drop of a finite family. -/
def dropOn (d i j : ℕ) (B : Finset (Monomial v (d-i))) : ℤ :=
  ((B.filter (fun w => d-j+1 ≤ w.weight)).card : ℤ) -
    ((B.filter (fun w => i+1 ≤ w.weight ∧ w.weight ≤ j)).card : ℤ)

private theorem shadowSize_eq_prefix_filter {D r M : ℕ} (rD : r ≤ D) :
    shadowSize v D r M = ((initialPrefix v D M).filter (fun w => w.weight ≤ r)).card := by
  simpa only [shadowSize,Fintype.card_coe] using
    Fintype.card_congr (shadowEquivWeightSlice rD _ (initialPrefix_lower v D M))

/-- The actual colex drop is the signed sum of its prefix's high and
low window counts, exactly the increment used in §6. -/
theorem drop_eq_dropOn_prefix {M : ℕ} (ij : i ≤ j) (half : 2*j ≤ d)
    (fits : M ≤ Fintype.card (Monomial v (d-i))) :
    drop v d i j M = dropOn d i j (initialPrefix v (d-i) M) := by
  classical
  let P := initialPrefix v (d-i) M
  have countHigh := Finset.card_filter_add_card_filter_not (s:=P) (fun w => w.weight ≤ d-j)
  have compHigh : P.filter (fun w => ¬ w.weight ≤ d-j) = P.filter (fun w => d-j+1 ≤ w.weight) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨inP,notSmall⟩
      exact ⟨inP,by omega⟩
    · rintro ⟨inP,big⟩
      exact ⟨inP,by omega⟩
  have Pcard : P.card = M := card_initialPrefix fits
  rw [compHigh,Pcard] at countHigh
  have countLow := Finset.card_filter_add_card_filter_not
    (s:=P.filter (fun w => w.weight ≤ j)) (fun w => w.weight ≤ i)
  have leftLow : (P.filter (fun w => w.weight ≤ j)).filter (fun w => w.weight ≤ i) =
      P.filter (fun w => w.weight ≤ i) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨inP,_⟩,small⟩
      exact ⟨inP,small⟩
    · rintro ⟨inP,small⟩
      exact ⟨⟨inP,small.trans ij⟩,small⟩
  have rightLow : (P.filter (fun w => w.weight ≤ j)).filter (fun w => ¬ w.weight ≤ i) =
      P.filter (fun w => i+1 ≤ w.weight ∧ w.weight ≤ j) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨inP,upper⟩,notSmall⟩
      exact ⟨inP,by omega,upper⟩
    · rintro ⟨inP,lower,upper⟩
      exact ⟨⟨inP,upper⟩,by omega⟩
  rw [leftLow,rightLow] at countLow
  unfold drop dropOn
  rw [shadowSize_eq_prefix_filter (by omega : i ≤ d-i),
    shadowSize_eq_prefix_filter (by omega : j ≤ d-i),shadowSize_eq_prefix_filter (by omega : d-j ≤ d-i)]
  change (M:ℤ) + ((P.filter (fun w => w.weight ≤ i)).card:ℤ) -
    ((P.filter (fun w => w.weight ≤ j)).card:ℤ) - ((P.filter (fun w => w.weight ≤ d-j)).card:ℤ) =
      ((P.filter (fun w => d-j+1 ≤ w.weight)).card : ℤ) -
        ((P.filter (fun w => i+1 ≤ w.weight ∧ w.weight ≤ j)).card : ℤ)
  omega

theorem dropOn_union (A B : Finset (Monomial v (d-i))) (separate : Disjoint A B) :
    dropOn d i j (A ∪ B) = dropOn d i j A + dropOn d i j B := by
  classical
  have separated (f : Monomial v (d-i) → Prop) [DecidablePred f] :
      Disjoint (A.filter f) (B.filter f) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.disjoint_left.mp separate) (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  unfold dropOn
  rw [Finset.filter_union,Finset.filter_union,Finset.card_union_of_disjoint (separated _),
    Finset.card_union_of_disjoint (separated _)]
  omega

/-- Subtracting exact prefix drops leaves the contribution of
precisely those terms in the intervening colex window. -/
theorem drop_sub_eq_dropOn_cut {a b : ℕ} (ij : i ≤ j) (half : 2*j ≤ d)
    (ab : a ≤ b) (fits : b ≤ Fintype.card (Monomial v (d-i))) :
    drop v d i j b - drop v d i j a = dropOn d i j (cutTerms v (d-i) a b) := by
  classical
  let A := initialPrefix v (d-i) a
  let B := cutTerms v (d-i) a b
  have partition : initialPrefix v (d-i) b = A ∪ B := by
    ext w
    simp only [A,B,Finset.mem_union,mem_initialPrefix,mem_cutTerms]
    omega
  have separate : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    simp only [A,mem_initialPrefix] at ha
    simp only [B,mem_cutTerms] at hb
    omega
  rw [drop_eq_dropOn_prefix ij half fits,drop_eq_dropOn_prefix ij half (ab.trans fits),
    partition,dropOn_union A B separate]
  change dropOn d i j A + dropOn d i j B - dropOn d i j A = dropOn d i j B
  omega

/-- Counting any subwindow inside one actual tail amounts to
intersecting its integer weights with the prescribed weight filter. -/
theorem tail_slice_filter_card {D p r : ℕ} (a : Fin v → ℕ) (pTail : tailDegree a ≤ p)
    (rD : r ≤ D) (B : Finset (Monomial (v+1) D))
    (slice : ∀ w, w∈B ↔ tailExponent w=a ∧ w.weight∈Finset.Icc p r)
    (W : Finset ℕ) :
    (B.filter (fun w => w.weight∈W)).card = (Finset.Icc p r ∩ W).card := by
  classical
  refine Finset.card_bij (fun w _ => w.weight) ?_ ?_ ?_
  · intro w hw
    obtain ⟨inB,inW⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_inter.mpr ⟨((slice w).mp inB).2,inW⟩
  · intro a ha b hb weightEq
    exact term_eq_of_tail_weight
      (((slice a).mp (Finset.mem_filter.mp ha).1).1.trans
        (((slice b).mp (Finset.mem_filter.mp hb).1).1.symm)) weightEq
  · intro k hk
    obtain ⟨inRange,inW⟩ := Finset.mem_inter.mp hk
    have low : tailDegree a ≤ k := pTail.trans (Finset.mem_Icc.mp inRange).1
    have high : k ≤ D := (Finset.mem_Icc.mp inRange).2.trans rD
    refine ⟨fillTail a k low high,Finset.mem_filter.mpr ⟨?_,?_⟩,weight_fillTail _ _ _ _⟩
    · rw [slice,tailExponent_fillTail,weight_fillTail]
      exact ⟨rfl,inRange⟩
    · rwa [weight_fillTail]

/-- The two finite reflection counts are exactly the contribution of
the real partial tail block, no hypothesized partition. -/
theorem dropOn_tail_slice {p r : ℕ} (a : Fin v → ℕ) (pTail : tailDegree a ≤ p)
    (rD : r ≤ d-i) (B : Finset (Monomial (v+1) (d-i)))
    (slice : ∀ w, w∈B ↔ tailExponent w=a ∧ w.weight∈Finset.Icc p r) :
    dropOn d i j B = ((highWeights d i j p r).card : ℤ) - ((lowWeights i j p r).card : ℤ) := by
  have hfilter : B.filter (fun w => d-j+1 ≤ w.weight) =
      B.filter (fun w => w.weight ∈ Finset.Icc (d-j+1) (d-i)) := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2,term_weight_le_degree w⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have lfilter : B.filter (fun w => i+1 ≤ w.weight ∧ w.weight ≤ j) =
      B.filter (fun w => w.weight ∈ Finset.Icc (i+1) j) := by
    ext w
    simp only [Finset.mem_Icc]
  rw [dropOn,hfilter,lfilter,tail_slice_filter_card a pTail rD B slice,
    tail_slice_filter_card a pTail rD B slice]
  rfl

end

end KiwiLean.R401.PrefixDropWeight
