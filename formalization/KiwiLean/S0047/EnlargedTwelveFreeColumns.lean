import KiwiLean.S0047.EnlargedTwelveRowData
import KiwiLean.S0047.EnlargedAdaptiveNumericRead
import KiwiLean.S0047.EnlargedAdaptiveShortTail
import KiwiLean.S0047.EnlargedAdaptiveOrdinaryCuts
import KiwiLean.S0047.EnlargedMediumEighth

/-! No borrowed leading column is needed in either thin-prefix branch
at index twelve. This permits a common direct allocation statement for
the thin prefixes and the rigid diagrams. The cut argument specializes
the general construction of EnlargedAdaptiveRealize to this case. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail Greedy YoungDiagram Finset

def FreeColumns (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (k a b B : ℕ) (pre raw ys : List ℕ),
    let xs := skipColumn raw (paritySkip r)
    8 ≤ k ∧ k ≤ 10 ∧ 3 ≤ a ∧ 2 ≤ b ∧
    a::b::(pre++raw) = μ.transpose.rowLens ∧
    B+5+deleted r raw = (staircase k).card+r%2 ∧ r%2 ≤ deleted r raw ∧
    Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) ∧
    allCuts (Demand.palette 12 k r) ((a-3)::(b-2)::pre) xs ys (remain xs ys) B

theorem rigid_columns {μ : YoungDiagram} {r : ℕ} (H : directData r μ) : FreeColumns μ r := by
  obtain ⟨a,b,B,raw,ys,A,C,rows,R⟩ := H
  exact ⟨8,a,b,B,[],raw,ys,by decide,by decide,A,C,rows.symm,R⟩

private theorem no_borrow {r d q : ℕ} (rp : 0 < r) (ru : r ≤ 20)
    (dp : 0 < d) (du : d ≤ 2) (mass : chosenDepth 12 d*q ≤ boundCols 12 r d) :
    borrow 12 r d q = 0 := by
  have K : ∀ i : Fin 20, ∀ e : Fin 2, ∀ v : Fin 10,
      chosenDepth 12 (e.val+1)*v.val ≤ boundCols 12 (i.val+1) (e.val+1) →
      borrow 12 (i.val+1) (e.val+1) v.val = 0 := by decide +kernel
  have qu : q < 10 := by
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> norm_num [boundCols,chosenDepth] at mass <;> omega
  have C := K ⟨r-1,by omega⟩ ⟨d-1,by omega⟩ ⟨q,qu⟩
  simpa only [Nat.sub_add_cancel rp,Nat.sub_add_cancel dp] using
    (C (by simpa only [Nat.sub_add_cancel rp,Nat.sub_add_cancel dp] using mass))

private theorem palette_size {k r : ℕ} (lo : 8 ≤ k) (hi : k ≤ 10) :
    let ds := Demand.palette 12 k r
    ds.length + (12-k-2)%2 = 2*12-2*k ∧ ds.sum + triangle k + r%2 = triangle 12+r ∧
      ∀ v ∈ ds, 0 < v := by
  interval_cases k <;> simp [Demand.palette,Demand.middle,Demand.four,triangle] <;> omega

set_option maxHeartbeats 1000000 in
theorem thin_columns {μ : YoungDiagram} {r : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (thin : ThinPrefix μ r) :
    FreeColumns μ r := by
  obtain ⟨d,dp,du,head,good⟩ := thin
  let j := chosenDepth 12 d
  let S := boundCols 12 r d
  have jp : 2 ≤ j := by unfold j; interval_cases d <;> decide
  have small : S < μ.card := by
    unfold S; interval_cases d <;> norm_num [boundCols,chosenDepth] <;> omega
  obtain ⟨q,u,eq,qp,mass,_,_,cap,floor,split⟩ := actual_prefix_break_at μ jp head small H N
  rw [← eq] at good
  have zero := no_borrow rp ru dp du mass
  obtain ⟨a,b,mid,top,_,one,two⟩ := split 0 (Or.inl rfl)
  simp only [ite_true,List.append_nil] at top
  let pre := a::b::mid
  let raw := μ.transpose.rowLens.drop j
  let xs := skipColumn raw (paritySkip r)
  let z := deleted r raw
  let k := pivot 12 r d q
  let ds := Demand.palette 12 k r
  let lead := (a-3)::(b-2)::mid
  have full : pre++raw = μ.transpose.rowLens := by rw [show pre = _ from top.symm]; exact List.take_append_drop ..
  have total : pre.sum+raw.sum = degree 12 r := by
    rw [← List.sum_append,full,sum_rowLens_eq_card,card_transpose]; exact area
  have preBound : pre.sum ≤ S := by rw [show pre = _ from top.symm,sum_take_rows]; exact head
  have len : pre.length = j := by
    rw [show pre = _ from top.symm,List.length_take]
    by_contra! h
    have short : μ.transpose.rowLens.length ≤ j := by omega
    rw [show pre = _ from top.symm,List.take_of_length_le short,sum_rowLens_eq_card,
      card_transpose] at preBound
    omega
  rw [top] at floor
  obtain ⟨K,U,step,paid,_⟩ := scalar_data good
  rw [zero,Nat.sub_zero] at paid
  obtain ⟨colors,dsMass,positive⟩ := palette_size (r:=r) K U
  obtain ⟨cz,rz,xc⟩ := Medium.deleted_cost r raw cap
  have parity := parity_mass r raw
  change xs.sum + z = raw.sum at parity
  change z ≤ q at cz
  change z ≤ r%2*q at rz
  have ord : raw.Pairwise (· ≥ ·) :=
    μ.transpose.rowLens_sorted.pairwise.sublist (List.drop_sublist j _)
  have xsOrd : xs.Pairwise (· ≥ ·) := by
    unfold xs skipColumn paritySkip
    split
    · exact ord.sublist (List.eraseIdx_sublist ..)
    · exact ord
  have zp : r%2 ≤ z := by
    by_cases odd : r%2=1
    · cases e : raw with
      | nil => rw [e,List.sum_nil] at total; change pre.sum + 0 = 78+2*r at total; omega
      | cons x t =>
        have pos := μ.transpose.pos_of_mem_rowLens x (by rw [← full,e]; simp)
        simp only [z,e,deleted,odd,ite_true,List.headD_cons]; omega
    · omega
  let B := triangle k+r%2-(5+z)
  have pay : B+5+z = triangle k+r%2 := by
    change 2*k + max (q+4) (S+5-2*12-(j-2)*q) ≤ triangle k at step
    unfold B; omega
  have geom : S-(j-1)*q ≤ B+ds.length := short_head_budget jp qp rz (by omega) pay step colors U
  have rm : degree 12 r-S-r%2*q ≤ xs.sum := by omega
  obtain ⟨ys,F,M,Uys,P,waste0⟩ := short_tail_of_area (by omega : 0 ≤ r) (by simp) xs xsOrd xc rm paid
  obtain ⟨rem,rc⟩ := remain_data F q xc
  have tally : B+ds.sum = lead.sum+(remain xs ys).sum := by
    have budget : lead.sum+5 = pre.sum := by simp only [lead,pre,List.sum_cons];omega
    change ds.sum+triangle k+r%2=triangle 12+r at dsMass
    change pre.sum+raw.sum=triangle 12+2*r at total
    omega
  refine ⟨k,a,b,B,mid,raw,ys,K,U,one,two,full,by rw [staircase_card];exact pay,zp,F,M,Uys,P,?_,tally,?_⟩
  · intro T
    exact (show waste xs ys T.card ≤ upperWaste 12 r d q T.card from
      by simpa only [upperWaste,zero,ite_true,Nat.add_zero,tailWaste] using waste0 T.card).trans
      (actual_subset_cuts good T).1
  intro T
  have td : T.card ≤ ds.length := by simpa using T.card_le_univ
  by_cases none : T = ∅
  · simp [none]
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr none)
  by_cases low : T.card ≤ q
  · have hq : q ≤ a := floor _ (by simp)
    have hq' : q ≤ b := floor _ (by simp)
    have mids : ∀ x ∈ mid, q ≤ x := fun x hx => floor _ (by simp [hx])
    have count : mid.length = j-2 := by simp only [pre,List.length_cons] at len; omega
    have amt : triangle 12+r-S-r%2*q ≤ (remain xs ys).sum := by
      change pre.sum+raw.sum=triangle 12+2*r at total
      omega
    have L := low_ordinary_columns (m:=12) (r:=r) (d:=d) mid (remain xs ys)
      qp low hq hq' le_rfl le_rfl mids rc
      (by simp only [zero,ite_true,Nat.sub_zero]; exact count)
      (by rw [zero,Nat.add_zero]; exact amt)
    apply ((actual_subset_cuts good T).2 pos low).trans
    simpa only [ List.cons_append,loanHead,zero,ite_true,List.append_nil] using L
  have enough : ds.length-T.card ≤ ∑ i ∈ Tᶜ, ds.get i := by
    calc
      _ = ∑ _i ∈ Tᶜ, (1:ℕ) := by simp [ds,Finset.card_compl]
      _ ≤ _ := sum_le_sum (fun i _ => positive _ (List.get_mem ..))
  have sub : List.Forall₂ (· ≤ ·) lead pre := by
    refine .cons (Nat.sub_le ..) (.cons (Nat.sub_le ..) ?_)
    exact List.forall₂_refl mid
  apply high_ordinary_columns lead pre (remain xs ys) (fun v hv => (rc v hv).trans (by omega))
    len floor preBound sub (by omega) td geom enough
  rw [Nat.add_assoc,T.sum_add_sum_compl ds.get,Demand.palette_as_fin]
  exact tally

#print axioms thin_columns
end
end KiwiLean.S0047.TwelveResidual
