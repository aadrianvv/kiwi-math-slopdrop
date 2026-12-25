import KiwiLean.S0047.EnlargedTwelveRowEnvelope
import KiwiLean.S0047.EnlargedTwistedParameters

/-! The depth-four branch and the exceptional radius nineteen now have
the same output, namely a concrete short load and certified row cuts
at their literal five leading rows. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail YoungDiagram

def FiveRows (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (f b c q v : ℕ) (l ys : List ℕ),
    μ.rowLens = f::b::c::q::v::l ∧ 6 ≤ f ∧ 0 < v ∧
    Fits ys (l.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0) ∧
    ∀ a k, a ≤ 4 → k ≤ (Demand.other 12).length →
      rowCuts r f b c q v (remain l ys) a k

theorem nineteen_rows {μ : YoungDiagram} (T : twistedData μ) : FiveRows μ 19 := by
  obtain ⟨l,ys,rows,F,M,B,K⟩ := T
  exact ⟨11,11,11,11,11,l,ys,rows,by decide,by decide,F,M,B,Or.inl rfl,K⟩

theorem depth_four_rows {μ : YoungDiagram} {r : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (three : rowPrefix μ 3 ≤ 22) (four : 28 ≤ rowPrefix μ 4)
    (height : 5 ≤ μ.colLen 0) : FiveRows μ r := by
  obtain ⟨f,b,c,q,v,l,rows⟩ := ColumnLR.first_five_of_length μ.rowLens
    (by rwa [length_rowLens])
  rw [← sum_take_rows,rows] at three four
  simp only [List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,Nat.add_zero,
    ← Nat.add_assoc] at three four
  have pos := μ.pos_of_mem_rowLens v (by rw [rows];simp)
  have ord := μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have ab : b ≤ f := (List.pairwise_cons.mp ord).1 _ (by simp)
  have bc : c ≤ b := (List.pairwise_cons.mp ord.of_cons).1 _ (by simp)
  have cq : q ≤ c := (List.pairwise_cons.mp ord.of_cons.of_cons).1 _ (by simp)
  have qv : v ≤ q := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons).1 _ (by simp)
  have cap : ∀ i ∈ l, i ≤ v := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons.of_cons).1
  have total := μ.sum_rowLens_eq_card
  rw [rows,area] at total
  simp only [List.sum_cons] at total
  have clip := clip_budget l (by decide : 4 ≤ 7) (fun i hi => (cap i hi).trans (by omega))
  have room : r+4 ≤ (l.map (min 4)).sum := by omega
  obtain ⟨ys,F,M,B,P⟩ := admissible_load (l.map (min 4)) r
    (ord.of_cons.of_cons.of_cons.of_cons.of_cons.map (min 4) (fun _ _ h => by omega))
    (by intro i hi; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi; exact min_le_left _ _)
    (by split <;> omega)
  obtain ⟨mass,bound⟩ := remain_data F v cap
  exact ⟨f,b,c,q,v,l,ys,rows,by omega,pos,F,M,B,P,
    row_envelope _ rp ru ab bc cq qv pos three four (by omega) bound⟩

theorem high_four_routes {μ : YoungDiagram} {r : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 28 ≤ rowPrefix μ 4) :
    LongBand μ r ∨ ThinPrefix μ r ∨ FiveRows μ r ∨
      (∃ ps l lo, certified μ r ps l lo ∧ Clearance ps) ∨ directData r μ := by
  obtain (L | P) | ⟨three,ht⟩ | ⟨cut,head⟩ := high_classifier rp ru area H N high
  · exact Or.inl L
  · exact Or.inr (Or.inl P)
  · exact Or.inr (Or.inr (Or.inl (depth_four_rows rp ru area three high ht)))
  obtain T | D | ⟨rad,W⟩ := corner_routes ru area cut head
  · exact Or.inr (Or.inr (Or.inr (Or.inl T)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr D)))
  · subst r
    exact Or.inr (Or.inr (Or.inl (nineteen_rows W)))

#print axioms depth_four_rows
#print axioms high_four_routes
end
end KiwiLean.S0047.TwelveResidual
