import KiwiLean.S0047.EnlargedTenSixData

/-! All upper radii at ten. The six-level staircase consumes four
leading columns and the designated column less its parity token.
The actual tableau is optimal throughout the index. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
namespace TenWide.Six

set_option maxHeartbeats 600000 in
private theorem final_columns {μ : YoungDiagram} {a b c d e r : ℕ} (l : List ℕ)
    (rp : 16 ≤ r) (ru : r ≤ 17)
    (full : μ.transpose.rowLens = a::b::c::d::e::l)
    (size : μ.card = 55+2*r)
    (au : a ≤ 11) (bu : b ≤ 9) (el : 8 ≤ e) (even : r = 16 → a ≤ 9) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  have mass := μ.transpose.sum_rowLens_eq_card
  have ord := μ.transpose.rowLens_sorted.pairwise
  rw [full] at ord mass
  simp only [List.sum_cons,card_transpose,size] at mass
  have ab := (List.pairwise_cons.mp ord).1 _ (by simp : b ∈ b::c::d::e::l)
  have bc := (List.pairwise_cons.mp ord.of_cons).1 _ (by simp : c ∈ c::d::e::l)
  have cd := (List.pairwise_cons.mp ord.of_cons.of_cons).1 _ (by simp : d ∈ d::e::l)
  have de := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons).1 _ (by simp : e ∈ e::l)
  have P := ord.of_cons.of_cons.of_cons.of_cons
  obtain ⟨floor,Q⟩ := List.pairwise_cons.mp P
  have orig := original_columns μ
  rw [full] at orig
  rcases (by omega : r = 16 ∨ r = 17) with rfl|rfl
  · have target : columnShape (0::a::b::c::d::e::l) = μ := by
      rw [←orig]
      apply eq_of_rows
      intro i
      simp [columnShape_rowLen]
    have cap : ∀ i ∈ e::l, i ≤ 9 := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      have := floor i h
      omega
    have pay : [a-6,b-5,c-5,d-5].sum+(e::l).sum = 50+16 := by
      simp only [List.sum_cons,List.sum_nil];omega
    refine apply_data (r:=16) (z:=0) (A:=6) (B:=5) (C:=5) (D:=5)
      μ target (by decide) seed16 (by omega) (by omega) (by omega)
      (by omega) pay cap ?_
    apply data le_rfl (by decide) le_rfl _ _ P cap (by rw [List.sum_cons];omega)
    · intro hi
      have J := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons).1 9 hi
      rw [List.sum_cons]
      omega
    exact ready test16 (by omega) (by omega) (by omega) (by omega) pay
  have target : columnShape (e::a::b::c::d::l) = μ := by
    rw [←orig]
    apply eq_of_rows
    intro i
    simp only [columnShape_rowLen,List.countP_cons]
    omega
  have cap : ∀ i ∈ l, i ≤ 9 := fun i hi => (floor i hi).trans (by omega)
  rcases (by omega : e = 8 ∨ e = 9) with rfl|rfl
  · have pay : [a-5,b-4,c-3,d-2].sum+l.sum = 50+17 := by
      simp only [List.sum_cons,List.sum_nil];omega
    refine apply_data (r:=17) (z:=8) (A:=5) (B:=4) (C:=3) (D:=2)
      μ target (by decide) seed17eight (by omega) (by omega) (by omega)
      (by omega) pay cap ?_
    apply data (by decide) le_rfl (by decide : 8 ≤ 9) _ _ Q floor (by omega) (by omega)
    exact ready test17eight (by omega) (by omega) (by omega) (by omega) pay
  · have pay : [a-4,b-4,c-3,d-2].sum+l.sum = 50+17 := by
      simp only [List.sum_cons,List.sum_nil];omega
    refine apply_data (r:=17) (z:=9) (A:=4) (B:=4) (C:=3) (D:=2)
      μ target (by decide) seed17nine (by omega) (by omega) (by omega)
      (by omega) pay cap ?_
    apply data (by decide) le_rfl le_rfl _ _ Q cap (by omega) (by omega)
    exact ready test17nine (by omega) (by omega) (by omega) (by omega) pay

theorem final_signed {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r) (L : Last μ r) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨_,rp,ru,ql,au,bu,even⟩ := L
  have e := μ.colLen_anti 4 5 (by decide)
  have width : 5 ≤ μ.rowLen 0 :=
    mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 4))
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le width
  let l := (List.range k).map (fun i => μ.colLen (5+i))
  refine final_columns (c:=μ.colLen 2) (d:=μ.colLen 3) l rp ru ?_ size au bu (ql.trans e) even
  rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
  rfl
end TenWide.Six

attribute [local irreducible] signedMultiplicity in
theorem ten_index_optimal (n : ℕ) (hn : 65 ≤ n) (hm : parityIndex n = 10) :
    OptimalSplitSource (largeTableau n hn) := by
  apply optimal_of_high_nonhooks n hn
  intro μ t H N high
  obtain S|L := TenWide.ten_signed_or_last hn hm t H N high
  · exact S
  have A := index_decomposition hn
  rw [hm] at A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  have B := TenWide.Six.final_signed size L
  have E : largeDiagram n hn =
      enlarged 10 (armRadius n/2) (1+armRadius n%2) (by decide) (by omega) := by
    unfold largeDiagram
    congr 1
  rw [←E] at B
  exact fun p => (B p).2 _ _ t

#print axioms TenWide.Six.final_signed
#print axioms ten_index_optimal
end
end KiwiLean.S0047
