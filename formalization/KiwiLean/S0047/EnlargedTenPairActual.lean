import KiwiLean.S0047.EnlargedTenPairShort
import KiwiLean.S0047.EnlargedTenDepthThreeComplete

/-! From the two kinds of short load to the actual signed source
with leading columns of height at least six. -/
namespace KiwiLean.S0047.TenWide.PairCuts
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail Greedy Shape Shape.ArmPacket TwelveResidual Finset

set_option maxHeartbeats 600000 in
theorem signed_data {r : ℕ} {μ : YoungDiagram}
    (size : μ.card = 55+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (head : rowPrefix μ.transpose 5 ≤ 2*r+13)
    (narrow : μ.rowLen 0 ≤ 18) (qp : 6 ≤ μ.colLen 5) (qu : μ.colLen 5 ≤ 9)
    (pack : ∀ xs : List ℕ, xs.Pairwise (· ≥ ·) → (∀ i ∈ xs, i ≤ μ.colLen 5) →
      xs.length ≤ 13 → 42-r%2*μ.colLen 5 ≤ xs.sum → Data xs r) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨p,u,eq,_,_,_,_,_,floor,check⟩ :=
    actual_prefix_break_at μ (by decide : 2 ≤ 5) head (by omega) H N
  obtain ⟨a,b,mid,E,len,one,two⟩ := check 0 (Or.inl rfl)
  simp only [ite_true,List.append_nil] at E
  let pre := a::b::mid
  change μ.transpose.rowLens.take 5 = pre at E
  let raw := μ.transpose.rowLens.drop 5
  let xs := skipColumn raw (paritySkip r)
  let z := deleted r raw
  let q := μ.colLen 5
  have full : pre++raw = μ.transpose.rowLens := by rw [←E];exact List.take_append_drop ..
  have total : pre.sum+raw.sum = 55+2*r := by
    rw [←List.sum_append,full,sum_rowLens_eq_card,card_transpose,size]
  have area : pre.sum ≤ 2*r+13 := by rw [←E,sum_take_rows];exact head
  have cap : ∀ i ∈ raw, i ≤ q := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_drop_iff_getElem.mp hi
    rw [get_rowLens,rowLen_transpose]
    exact μ.colLen_anti _ _ (by omega)
  have ord : raw.Pairwise (· ≥ ·) :=
    μ.transpose.rowLens_sorted.pairwise.sublist (List.drop_sublist 5 _)
  have ordered : xs.Pairwise (· ≥ ·) := by
    unfold xs skipColumn paritySkip
    split
    · exact ord.sublist (List.eraseIdx_sublist ..)
    · exact ord
  have parity : xs.sum + z = raw.sum := parity_mass r raw
  obtain ⟨cost,price,xc⟩ := Medium.deleted_cost r raw cap
  change z ≤ q at cost
  change z ≤ r%2*μ.colLen 5 at price
  have zp : r%2 ≤ z := by
    by_cases odd : r%2 = 1
    · cases e : raw with
      | nil => rw [e,List.sum_nil] at total;omega
      | cons h t =>
        have A := μ.transpose.pos_of_mem_rowLens h
          (by rw [←full];exact List.mem_append_right _ (by rw [e];simp))
        simp only [z,e,deleted,odd,ite_true,List.headD_cons];omega
    · omega
  have bound : q ≤ p := by rw [eq];exact μ.colLen_anti _ _ (by decide)
  rw [E] at floor
  unfold pre at floor
  have ap : 6 ≤ a := qp.trans (bound.trans (floor _ (by simp)))
  have bp : q ≤ b := bound.trans (floor _ (by simp))
  have width : xs.length ≤ 13 := by
    have L : raw.length ≤ 13 := by
      unfold raw
      rw [List.length_drop,length_rowLens,colLen_transpose]
      omega
    unfold xs skipColumn paritySkip
    split
    · exact (List.eraseIdx_sublist ..).length_le.trans L
    · exact L
  obtain ⟨ys,F,M,U,P,W⟩ := pack xs ordered xc width (by omega)
  obtain ⟨rem,rc⟩ := remain_data F q xc
  change (remain xs ys).sum + ys.sum = xs.sum at rem
  let B := 31+r%2-z
  have pay : B+5+z = 36+r%2 := by unfold B;omega
  have tally : B+(Demand.palette 10 8 r).sum =
      ((a-3)::(b-2)::mid).sum+(remain xs ys).sum := by
    have base : ((a-3)::(b-2)::mid).sum+5 = pre.sum := by simp only [pre,List.sum_cons];omega
    rw [Demand.palette,List.sum_append,Demand.four_sum]
    change B+(0+(19+r-r%2)) = _
    omega
  refine ColumnLR.signed_short_columns_of_arm μ (by decide : 10 ≤ 10) (by decide)
    (by decide) BaseCert.verified_regular_8 mid raw ys one two full (B:=B)
    (by rw [staircase_card];exact pay) zp F U ?_ ?_
  · rcases P with odd|even
    · exact (arm_of_load checkedShortArmSeeds ys M U (Or.inl odd)).2
    · exact arm_of_low_even ys M U even
  have card (T : Finset (Fin (Demand.palette 10 8 r).length)) : T.card ≤ 4 :=
    T.card_le_univ.trans (by simp [Demand.palette,Demand.middle,Demand.four])
  refine ⟨?_,tally,?_⟩
  · intro T
    have I := (W T.card (card T)).1
    unfold need ds at I
    change waste xs ys T.card ≤ _
    have L := sum_bound (Demand.palette 10 8 r) (Demand.palette 10 8 r) T
    have G := T.sum_add_sum_compl (Demand.palette 10 8 r).get
    rw [Demand.palette_as_fin] at G
    omega
  intro T
  apply (sum_bound (Demand.palette 10 8 r) (Demand.palette 10 8 r) T).trans
  apply (W T.card (card T)).2.trans
  have floor' : ∀ i ∈ mid, T.card ≤ i := fun i hi => (card T).trans
    ((by omega : 4 ≤ p).trans (floor _ (by simp [hi])))
  have F' := floor_clip_eq mid floor'
  have K := card T
  have J : 6 ≤ b := qp.trans bp
  change mid.length = 3 at len
  change min T.card 3 + 4*T.card + ((remain xs ys).map (min T.card)).sum ≤
    ((((a-3)::(b-2)::mid)++remain xs ys).map (min T.card)).sum
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,F',len]
  omega

theorem six_seven {r : ℕ} {μ : YoungDiagram} (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (S : Second μ r) (small : μ.colLen 5 ≤ 7) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨C,rp,_,head,qp,qu,_⟩ := S
  apply signed_data size H N head C.1 qp qu
  intro xs ord cap width mass
  have P := Nat.mul_le_mul_left (r%2) small
  exact data rp ru xs ord (fun i hi => (cap i hi).trans small) width (by omega)

#print axioms six_seven
end
end KiwiLean.S0047.TenWide.PairCuts
