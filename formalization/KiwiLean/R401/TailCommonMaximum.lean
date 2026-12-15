module

public import KiwiLean.R401.PrefixDropWeight

@[expose] public section

/-!
# R401 §6: one maximizing prefix for every lower endpoint

Before the last tail block, the remaining terms of any earlier
partial block and all complete blocks form an upward-closed set in
each tail. Reflect its low weights to high ones without leaving that
set; thus no earlier cut beats the boundary of the last block.
Inside the last block use the proved finite reflection sign. Keep
the last incomplete block when the tail degree plus the final
weight is at least d+1, and otherwise omit it. This decision has
no dependence on the intermediate degree j.
-/

namespace KiwiLean.R401.TailCommonMaximum

open ColexShadow Monomial ColexTailBlock LowerInterval TailBlockSign PrefixDropWeight

noncomputable section

variable {v D d i j : ℕ}

/-- The first term of the block: all the weight is in the fixed tail. -/
def firstOfTail (T : Monomial (v+1) D) : Monomial (v+1) D :=
  fillTail (tailExponent T) (tailDegree (tailExponent T)) le_rfl
    ((tailDegree_le_weight T).trans (term_weight_le_degree T))

@[simp] theorem tailExponent_first (T : Monomial (v+1) D) :
    tailExponent (firstOfTail T) = tailExponent T := tailExponent_fillTail _ _ _ _

@[simp] theorem weight_first (T : Monomial (v+1) D) :
    (firstOfTail T).weight = tailDegree (tailExponent T) := weight_fillTail _ _ _ _

theorem firstOfTail_le (T : Monomial (v+1) D) : firstOfTail T ≤ T := by
  apply term_le_of_same_tail_weight_le (tailExponent_first T)
  rw [weight_first]
  exact tailDegree_le_weight T

theorem term_lt_first_iff (T w : Monomial (v+1) D) :
    w < firstOfTail T ↔ toColex (tailExponent w) < toColex (tailExponent T) := by
  rw [term_lt_iff_tail_lt_or_weight,tailExponent_first,weight_first]
  constructor
  · rintro (lt | ⟨same,small⟩)
    · exact lt
    · have bound := tailDegree_le_weight w
      rw [same] at bound
      omega
  · exact Or.inl

private theorem position_le_iff {v D : ℕ} {a b : Monomial v D} :
    position a ≤ position b ↔ a ≤ b := (enumeration v D).symm.le_iff_le

private theorem position_enumeration {v D : ℕ} (k : Fin (Fintype.card (Monomial v D))) :
    position (enumeration v D k) = k.val :=
  congrArg Fin.val ((enumeration v D).symm_apply_apply k)

private theorem weight_le_of_same_tail_le {a b : Monomial (v+1) D}
    (same : tailExponent a = tailExponent b) (before : a ≤ b) : a.weight ≤ b.weight := by
  by_contra! gt
  exact (not_lt_of_ge before) (term_lt_iff_tail_lt_or_weight.mpr (Or.inr ⟨same.symm,gt⟩))

/-- The terms from the beginning of a tail up to W, inclusive,
are exactly the initial weight interval of that tail. -/
theorem cut_from_first_eq_slice {T W : Monomial (v+1) D} (same : tailExponent W = tailExponent T)
    (w : Monomial (v+1) D) :
    w ∈ cutTerms (v+1) D (position (firstOfTail T)) (position W+1) ↔
      tailExponent w = tailExponent T ∧
        w.weight ∈ Finset.Icc (tailDegree (tailExponent T)) W.weight := by
  rw [mem_cutTerms,Nat.lt_succ_iff,position_le_iff,position_le_iff,Finset.mem_Icc]
  constructor
  · rintro ⟨lower,upper⟩
    have tailEq := (same_tail_of_between lower upper ((tailExponent_first T).trans same.symm)).trans
      (tailExponent_first T)
    have pSmall := tailDegree_le_weight w
    rw [tailEq] at pSmall
    exact ⟨tailEq,pSmall,weight_le_of_same_tail_le (tailEq.trans same.symm) upper⟩
  · rintro ⟨tailEq,minimum,maximum⟩
    exact ⟨term_le_of_same_tail_weight_le ((tailExponent_first T).trans tailEq.symm) (by
      rwa [weight_first]),term_le_of_same_tail_weight_le (tailEq.trans same.symm) maximum⟩

/-- The terms strictly after W and ending at T, within one tail,
are exactly the remaining weight interval. -/
theorem cut_after_eq_slice {T W : Monomial (v+1) D} (same : tailExponent W = tailExponent T)
    (w : Monomial (v+1) D) :
    w ∈ cutTerms (v+1) D (position W+1) (position T+1) ↔
      tailExponent w = tailExponent T ∧ w.weight ∈ Finset.Icc (W.weight+1) T.weight := by
  rw [mem_cutTerms,Finset.mem_Icc]
  constructor
  · rintro ⟨lo,hi⟩
    have earlier : W < w := position_lt_iff.mp (by omega)
    have later : w ≤ T := position_le_iff.mp (by omega)
    have tailEq := (same_tail_of_between earlier.le later same).trans same
    have strictWeight : W.weight < w.weight := by
      rcases term_lt_iff_tail_lt_or_weight.mp earlier with tail | ⟨_,lt⟩
      · rw [same,tailEq] at tail
        exact False.elim ((lt_irrefl _) tail)
      · exact lt
    exact ⟨tailEq,strictWeight,weight_le_of_same_tail_le tailEq later⟩
  · rintro ⟨tailEq,lo,hi⟩
    have earlier := term_lt_iff_tail_lt_or_weight.mpr (Or.inr ⟨same.trans tailEq.symm,lo⟩)
    have later := term_le_of_same_tail_weight_le tailEq hi
    exact ⟨position_lt_iff.mpr earlier,Nat.lt_succ_iff.mpr (position_le_iff.mpr later)⟩

/-- A window that ends just before a new tail block is upward
closed within every tail it contains. -/
theorem cut_before_first_is_suffix (T : Monomial (v+1) D) (a : ℕ)
    {w : Monomial (v+1) D} (wIn : w ∈ cutTerms (v+1) D a (position (firstOfTail T)))
    {z : Monomial (v+1) D} (same : tailExponent z = tailExponent w) (higher : w.weight ≤ z.weight) :
    z ∈ cutTerms (v+1) D a (position (firstOfTail T)) := by
  obtain ⟨lo,hi⟩ := (mem_cutTerms w).mp wIn
  apply (mem_cutTerms z).mpr
  refine ⟨lo.trans (position_le_iff.mpr (term_le_of_same_tail_weight_le same.symm higher)),?_⟩
  have earlier := (term_lt_first_iff T w).mp (position_lt_iff.mp hi)
  exact position_lt_iff.mpr ((term_lt_first_iff T z).mpr (by rwa [same]))

/-- The union of earlier full blocks and a possible initial suffix
has nonnegative contribution: reflection acts inside each tail. -/
theorem dropOn_nonnegative_of_tail_suffix (ij : i ≤ j) (half : 2*j ≤ d)
    (B : Finset (Monomial (v+1) (d-i)))
    (suffix : ∀ w∈B, ∀ z, tailExponent z = tailExponent w → w.weight ≤ z.weight → z∈B) :
    0 ≤ dropOn d i j B := by
  classical
  let flip (w : Monomial (v+1) (d-i)) := d+1-w.weight
  let reflect (w : Monomial (v+1) (d-i)) : Monomial (v+1) (d-i) :=
    if fits : tailDegree (tailExponent w) ≤ flip w ∧ flip w ≤ d-i
    then fillTail (tailExponent w) (flip w) fits.1 fits.2 else w
  have spec (w : Monomial (v+1) (d-i)) (low : i+1 ≤ w.weight ∧ w.weight ≤ j) :
      tailExponent (reflect w) = tailExponent w ∧ (reflect w).weight = flip w := by
    have tailFit := tailDegree_le_weight w
    have fits : tailDegree (tailExponent w) ≤ flip w ∧ flip w ≤ d-i := by
      dsimp [flip]
      omega
    simp only [reflect,dite_eq_left fits,tailExponent_fillTail,weight_fillTail,and_self]
  have counts : (B.filter (fun w => i+1 ≤ w.weight ∧ w.weight ≤ j)).card ≤
      (B.filter (fun w => d-j+1 ≤ w.weight)).card := by
    apply Finset.card_le_card_of_injOn reflect
    · intro w inLow
      obtain ⟨inB,low⟩ := Finset.mem_filter.mp inLow
      obtain ⟨tailEq,weightEq⟩ := spec w low
      have later : w.weight ≤ (reflect w).weight := by rw [weightEq]; dsimp [flip]; omega
      apply Finset.mem_filter.mpr
      refine ⟨suffix w inB (reflect w) tailEq later,?_⟩
      rw [weightEq]
      dsimp [flip]
      omega
    · intro w hw z hz same
      obtain ⟨tailW,weightW⟩ := spec w (Finset.mem_filter.mp hw).2
      obtain ⟨tailZ,weightZ⟩ := spec z (Finset.mem_filter.mp hz).2
      apply term_eq_of_tail_weight
      · rw [← tailW,← tailZ,same]
      · have reflectedEqual : flip w = flip z := weightW.symm.trans (by rw [same,weightZ])
        dsimp [flip] at reflectedEqual
        have lowW := (Finset.mem_filter.mp hw).2.2
        have lowZ := (Finset.mem_filter.mp hz).2.2
        omega
  unfold dropOn
  omega

/-- Before the last tail starts, every prefix is dominated by its
starting boundary for every j at once. -/
theorem drop_le_before_first (T : Monomial (v+1) (d-i)) {a : ℕ}
    (before : a ≤ position (firstOfTail T)) (ij : i ≤ j) (half : 2*j ≤ d) :
    drop (v+1) d i j a ≤ drop (v+1) d i j (position (firstOfTail T)) := by
  have nonnegative := dropOn_nonnegative_of_tail_suffix ij half
    (cutTerms (v+1) (d-i) a (position (firstOfTail T)))
    (fun _ hw _ same higher => cut_before_first_is_suffix T a hw same higher)
  rw [← drop_sub_eq_dropOn_cut ij half before
    ((enumeration (v+1) (d-i)).symm (firstOfTail T)).isLt.le] at nonnegative
  exact sub_nonneg.mp nonnegative

/-- A prefix ending at N has a single subprefix maximizing the
source's drop at every allowed j. The choice is between N and
the start of its final tail block, by the sign threshold. -/
theorem exists_common_max_prefix {N : ℕ}
    (fits : N ≤ Fintype.card (Monomial (v+1) (d-i))) :
    ∃ M ≤ N, ∀ k ≤ N, ∀ j, i ≤ j → 2*j ≤ d →
      drop (v+1) d i j k ≤ drop (v+1) d i j M := by
  classical
  cases N with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro k hk j ij half
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact le_rfl
  | succ N =>
    let T : Monomial (v+1) (d-i) := enumeration (v+1) (d-i) ⟨N,fits⟩
    have posT : position T = N := position_enumeration _
    let start := position (firstOfTail T)
    let p := tailDegree (tailExponent T)
    have startLimit : start ≤ N+1 := by
      have hs := position_le_iff.mpr (firstOfTail_le T)
      rw [posT] at hs
      exact hs.trans (Nat.le_succ N)
    by_cases keep : d+1 ≤ p+T.weight
    · refine ⟨N+1,le_rfl,?_⟩
      intro k kN j ij half
      by_cases prior : k ≤ start
      · apply (drop_le_before_first T prior ij half).trans
        have contribution : 0 ≤ dropOn d i j (cutTerms (v+1) (d-i) start (N+1)) := by
          have cutEq : cutTerms (v+1) (d-i) start (N+1) =
              cutTerms (v+1) (d-i) start (position T+1) := by rw [posT]
          rw [cutEq]
          rw [dropOn_tail_slice (tailExponent T) le_rfl (term_weight_le_degree T) _
            (cut_from_first_eq_slice rfl)]
          have counts := low_card_le_high_of_sum_ge ij half keep
          exact sub_nonneg.mpr (by exact_mod_cast counts)
        rw [← drop_sub_eq_dropOn_cut ij half startLimit fits] at contribution
        exact sub_nonneg.mp contribution
      · let W : Monomial (v+1) (d-i) := enumeration (v+1) (d-i) ⟨k-1,by omega⟩
        have posW : position W+1 = k := by
          have value : position W=k-1 := position_enumeration _
          omega
        have firstLe : firstOfTail T ≤ W := position_le_iff.mp (by omega)
        have WT : W ≤ T := position_le_iff.mp (by omega)
        have same : tailExponent W = tailExponent T :=
          (same_tail_of_between firstLe WT (tailExponent_first T)).trans (tailExponent_first T)
        have lower : p ≤ W.weight := by
          have h := tailDegree_le_weight W
          rwa [same] at h
        have contribution : 0 ≤ dropOn d i j (cutTerms (v+1) (d-i) k (N+1)) := by
          have cutEq : cutTerms (v+1) (d-i) k (N+1) =
              cutTerms (v+1) (d-i) (position W+1) (position T+1) := by rw [posT,posW]
          rw [cutEq]
          rw [dropOn_tail_slice (tailExponent T) (lower.trans (Nat.le_succ _)) (term_weight_le_degree T) _
            (cut_after_eq_slice same)]
          have counts := low_card_le_high_of_sum_ge ij half (show d+1 ≤ W.weight+1+T.weight by omega)
          exact sub_nonneg.mpr (by exact_mod_cast counts)
        rw [← drop_sub_eq_dropOn_cut ij half kN fits] at contribution
        exact sub_nonneg.mp contribution
    · refine ⟨start,startLimit,?_⟩
      intro k kN j ij half
      by_cases prior : k ≤ start
      · exact drop_le_before_first T prior ij half
      · let W : Monomial (v+1) (d-i) := enumeration (v+1) (d-i) ⟨k-1,by omega⟩
        have posW : position W+1 = k := by
          have value : position W=k-1 := position_enumeration _
          omega
        have firstLe : firstOfTail T ≤ W := position_le_iff.mp (by omega)
        have WT : W ≤ T := position_le_iff.mp (by omega)
        have same : tailExponent W = tailExponent T :=
          (same_tail_of_between firstLe WT (tailExponent_first T)).trans (tailExponent_first T)
        have upper : W.weight ≤ T.weight := weight_le_of_same_tail_le same WT
        have contribution : dropOn d i j (cutTerms (v+1) (d-i) start k) ≤ 0 := by
          have cutEq : cutTerms (v+1) (d-i) start k =
              cutTerms (v+1) (d-i) start (position W+1) := by rw [posW]
          rw [cutEq]
          rw [dropOn_tail_slice (tailExponent T) le_rfl (term_weight_le_degree W) _
            (cut_from_first_eq_slice same)]
          have counts := high_card_le_low_of_sum_le ij half (show p+W.weight ≤ d+1 by omega)
          exact sub_nonpos.mpr (by exact_mod_cast counts)
        rw [← drop_sub_eq_dropOn_cut ij half (by omega) (kN.trans fits)] at contribution
        exact sub_nonpos.mp contribution

end

end KiwiLean.R401.TailCommonMaximum
