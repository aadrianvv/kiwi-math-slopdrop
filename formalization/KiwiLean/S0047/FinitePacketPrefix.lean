import KiwiLean.S0047.FinitePeakFrequency

/-! Any target height can use the sorted repeated-row packet test.
A threshold bounds a prefix by the uniform contribution below it
and the sum of all excesses above it. Picking the last frequency in
the sorted prefix gives a sharp bound without certifying a sort. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset

def packetBound (v : List ℕ) (k b : ℕ) := k*b + ∑ x ∈ v.toFinset, (x*v.count x-b)

private theorem row_prefix_packet_bound {v : List ℕ} {θ : YoungDiagram}
    (x : ℕ → ℕ) (inj : Set.InjOn x (↑(range (θ.colLen 0)) : Set ℕ))
    (rows : ∀ i, i < θ.colLen 0 → θ.rowLen i = x i * v.count (x i)) (k b : ℕ) :
    rowPrefix θ k ≤ packetBound v k b := by
  let m := min k (θ.colLen 0)
  have low : m ≤ k := min_le_left ..
  have high : m ≤ θ.colLen 0 := min_le_right ..
  have E : rowPrefix θ k = rowPrefix θ m := by
    by_cases h : k ≤ θ.colLen 0
    · simp [m,min_eq_left h]
    rw [rowPrefix_eq_card θ (by omega : θ.colLen 0 ≤ k),rowPrefix_eq_card θ
      (by dsimp only [m];omega : θ.colLen 0 ≤ m)]
  have I : Set.InjOn x (↑(range m) : Set ℕ) :=
    inj.mono (by intro i hi; exact mem_range.mpr ((mem_range.mp hi).trans_le high))
  have sub : (range m).image x ⊆ v.toFinset := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have q := (mem_range.mp hi).trans_le high
    have positive : 0 < θ.rowLen i :=
      mem_iff_lt_rowLen.mp (show (i,0) ∈ θ from mem_iff_lt_colLen.mpr q)
    by_contra outside
    have h : x i ∉ v := by simpa using outside
    rw [rows i q,List.count_eq_zero_of_not_mem h,mul_zero] at positive
    omega
  rw [E]
  calc
    rowPrefix θ m ≤ ∑ i ∈ range m, (b+(x i*v.count (x i)-b)) := by
      apply sum_le_sum
      intro i hi
      rw [rows i ((mem_range.mp hi).trans_le high)]
      omega
    _ = m*b + ∑ j ∈ (range m).image x, (j*v.count j-b) := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_image I]
    _ ≤ packetBound v k b := Nat.add_le_add (Nat.mul_le_mul_right _ low)
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

theorem ordinary_of_packet_bounds (v : List ℕ) (positive : ∀ a ∈ v, 0 < a) (mass : 0 < v.sum)
    {μ : YoungDiagram} (size : μ.card = v.sum)
    (bounds : ∀ k, 0 < k → k < μ.colLen 0 → ∃ b, packetBound v k b ≤ rowPrefix μ k) :
    SomeSign (rowsShape v) μ := by
  let C := columnShape v
  let a := canonicalTableau C (columnShape_card v)
  let t := canonicalTableau μ size
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_labelled (columnLengthWord a) mass
  choose g hg using hF
  let x (i : ℕ) := if hi : i < θ.colLen 0 then (g ⟨i,hi⟩).val+1 else 0
  have I : Set.InjOn x (↑(range (θ.colLen 0)) : Set ℕ) := by
    intro i hi j hj he
    have p := mem_range.mp hi
    have q := mem_range.mp hj
    simp only [x,dite_eq_left p,dite_eq_left q] at he
    have E : g ⟨i,p⟩ = g ⟨j,q⟩ := Fin.ext (by omega)
    have J := (hg ⟨i,p⟩).1
    rw [E,(hg ⟨j,q⟩).1] at J
    exact congrArg Fin.val J.symm
  have R (i : ℕ) (hi : i < θ.colLen 0) : θ.rowLen i = x i * v.count (x i) := by
    have H := (hg ⟨i,hi⟩).2
    change θ.rowLen i = _ at H
    rw [H,column_frequency]
    have E : v.count (x i) = C.transpose.rowLens.count (x i) :=
      (columnShape_rows_permutation v positive).count_eq _
    rw [E]
    simp only [x,dite_eq_left hi]
  have hd : Dominates μ θ := by
    intro k
    by_cases high : μ.colLen 0 ≤ k
    · rw [rowPrefix_eq_card μ high,size,←hθ]
      exact rowPrefix_le_card _ _
    by_cases zero : k=0
    · simp [zero,rowPrefix]
    obtain ⟨b,hb⟩ := bounds k (by omega) (by omega)
    exact (row_prefix_packet_bound x I R k b).trans hb
  obtain ⟨p,hp⟩ := SomeSign.of_ordinary a t
    (kronecker_pos_of_column_content a t θ (size.trans hθ.symm) hd f hf)
  exact ⟨p,hp.source_transpose⟩

#print axioms ordinary_of_packet_bounds
end
end KiwiLean.S0047.Shape
