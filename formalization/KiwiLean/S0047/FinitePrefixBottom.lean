import KiwiLean.S0047.FinitePrefixFour

/-! Small bottom intervals at height four are closed under horizontal addition.
A staircase interval can realize any partition of its area. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape
  Finset Twist TripleCap
set_option maxHeartbeats 1500000

theorem LowerAt.join {k : ℕ} {a b c d : List ℕ}
    (l : LowerAt k a b) (r : LowerAt k c d) : LowerAt k (a++c) (b++d) := by
  obtain ⟨p,h⟩ := l
  obtain ⟨q,g⟩ := r
  obtain ⟨hp,_⟩ := h.2
  obtain ⟨hq,_⟩ := g.2
  unfold LowerAt
  rw [rev_append,rev_append]
  exact ⟨_,g.horizontal h (hAdd_bounded hq hp)⟩

theorem LowerAt.perm {k : ℕ} {a b c d : List ℕ}
    (h : LowerAt k a b) (s : c.Perm a) (t : d.Perm b) : LowerAt k c d := by
  unfold LowerAt
  rw [Marked.perm_shape s,Marked.perm_shape t]
  exact h

theorem staircase_lower {m : ℕ} {s v : List ℕ} (pos : 1 ≤ m) (small : m ≤ 4)
    (source : columnShape s = staircase m) (sz : v.sum = (staircase m).card) :
    LowerAt 4 s v := by
  have t : (columnShape v).card = (staircase m).card := by
    rw [columnShape_card,sz]
  unfold LowerAt
  rw [source]
  exact bottom_cyclic_some pos small (by rw [staircase_colLen];omega) (canonicalTableau _ t)

theorem stair_one : LowerAt 4 [1] [1] := by
  refine staircase_lower (m:=1) (by decide) (by decide) ?_ (by rw [staircase_card];decide)
  apply eq_of_rows
  intro i
  rw [columnShape_rowLen,staircase_rowLen]
  simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
  split_ifs <;>omega

theorem stair_two {v : List ℕ} (size : v.sum = 3) : LowerAt 4 [2,1] v := by
  refine staircase_lower (m:=2) (by decide) (by decide) ?_ (by rw [staircase_card];exact size)
  apply eq_of_rows
  intro i
  rw [columnShape_rowLen,staircase_rowLen]
  simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
  split_ifs <;>omega

theorem stair_four {v : List ℕ} (size : v.sum = 10) : LowerAt 4 [4,3,2,1] v :=
  staircase_lower (by decide) le_rfl stair4 (by rw [staircase_card];exact size)

theorem short_nine {c : List ℕ} (size : c.sum = 9) (low : ∀ i ∈ c, i ≤ 3)
    (wide : 4 ≤ (columnShape c).rowLen 0)
    (two : 8 ≤ (columnShape c).rowLen 0 + (columnShape c).rowLen 1) :
    LowerAt 4 [4,3,1,1] c := by
  let α := columnShape [4,3,1,1]
  let μ := columnShape c
  have ha : α.card = 9 := columnShape_card _
  have hμ : μ.card = 9 := (columnShape_card c).trans size
  have h₃ : μ.colLen 0 ≤ 3 := bounded low
  have h₄ : α.colLen 0 ≤ 4 := bounded (by decide)
  let a := canonicalTableau _ ha
  let t := canonicalTableau _ hμ
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_shape (columnLengthWord a) (by decide)
  have bound (j : ℕ) : θ.rowLen j ≤ 4 := by
    by_cases h : j < θ.colLen 0
    · obtain ⟨r,hr⟩ := hF ⟨j,h⟩
      change θ.rowLen j = _ at hr
      have s : α.transpose.rowLens = [4,3,1,1] := col_read (by decide) (by decide)
      rw [hr,column_frequency,s]
      have M : ∀ k ∈ List.range 4, (k+1)*[4,3,1,1].count (k+1) ≤ 4 := by decide
      exact M _ (List.mem_range.mpr (r.isLt.trans_le h₄))
    rw [rowLen_zero_of_height_le θ (by omega)]
    decide
  have hd : Dominates μ θ := by
    intro k
    rcases k with _|k
    · simp [rowPrefix]
    rcases k with _|k
    · change rowPrefix θ 1 ≤ rowPrefix μ 1
      simp only [rowPrefix,sum_range_one]
      exact (bound 0).trans wide
    rcases k with _|k
    · change rowPrefix θ 2 ≤ rowPrefix μ 2
      simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add]
      exact (Nat.add_le_add (bound 0) (bound 1)).trans two
    rw [rowPrefix_eq_card μ (by omega),hμ,←hθ]
    exact rowPrefix_le_card _ _
  exact ⟨true,Masked.of_one a t (column_mask_content a t (h₄.trans (by decide)) h₄ θ
    (hμ.trans hθ.symm) hd f hf)⟩

#print axioms LowerAt.join
#print axioms stair_four
#print axioms short_nine
end
end KiwiLean.S0047.FiniteCore.Prefix
