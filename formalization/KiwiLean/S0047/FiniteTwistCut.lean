import KiwiLean.S0047.FiniteTwistFrame

/-! The second row bounds every slot below the first. Either all
selected slots have maximum size, or every residual slot is strictly
smaller than this maximum. -/
namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset
set_option maxHeartbeats 1500000

def Budget (ds : List ℕ) (r x y : ℕ) : Prop :=
  let f := x-slimA x
  let g := y-slimB x
  let m := ds.sum-f-g
  ∀ t ∈ List.range x,
    exactCutBound ds t ≤ min t f + min t g + r*min t (y-1) +
      concentrated y (min t y) (m-r*(y-1)) ∧
    (1 < y → 0 < r → exactCutBound ds t ≤ min t f + min t g +
      concentrated (y-1) (min t (y-1)) m)

instance (ds : List ℕ) (r x y : ℕ) : Decidable (Budget ds r x y) := by
  unfold Budget
  dsimp only
  infer_instance

private theorem clips {I : Type*} [DecidableEq I] (s : Finset I) (z : I → ℕ)
    {q t A : ℕ} (qp : 0 < q) (bound : ∀j∈s,z j ≤ q) (mass : A ≤ ∑j∈s,z j) :
    concentrated q (min t q) A ≤ ∑j∈s,min t (z j) := by
  refine (clipped_finset s z qp (min_le_right t q) bound mass).trans ?_
  apply le_of_eq
  exact sum_congr rfl (fun j hj => by rw [min_assoc,min_eq_right (bound j hj)])

theorem budget_cut {ds : List ℕ} {r x w y t : ℕ} (caps : Fin w → ℕ)
    (fit : r ≤ w) (yp : 0 < y) (tx : t < x)
    (pos : ∀j,0 < caps j) (cy : ∀j,caps j ≤ y)
    (mono : ∀i j : Fin w, i < j → caps j ≤ caps i)
    (budget : Budget ds r x y)
    (mass : (x-slimA x)+(y-slimB x)+(∑j,(caps j-slimShort r j)) = ds.sum) :
    exactCutBound ds t ≤
      min t (x-slimA x)+min t (y-slimB x)+∑j:Fin w,min t (caps j-slimShort r j) := by
  classical
  let z := fun j : Fin w => caps j-slimShort r j
  let f := x-slimA x
  let g := y-slimB x
  change f+g+(∑j,z j)=ds.sum at mass
  change _ ≤ min t f+min t g+∑j,min t (z j)
  let sel : Finset (Fin w) := univ.filter (fun j => j.val<r)
  have ss : ∀j : Fin w,j∈sel ↔ j.val < r := by intro j;simp [sel]
  have sr : sel.card = r := by
    calc sel.card = Fintype.card {i:Fin w // i.val<r} :=
           (Fintype.card_of_subtype _ (fun j=>by simp [sel])).symm
         _ = r := Fintype.card_fin_lt_of_le fit
  obtain ⟨A,B⟩ := budget t (List.mem_range.mpr tx)
  change exactCutBound ds t ≤ min t f+min t g+r*min t (y-1)+
    concentrated y (min t y) (ds.sum-f-g-r*(y-1)) at A
  by_cases all : ∀j∈sel,caps j = y
  · have zEq (j : Fin w) (hj : j∈sel) : z j = y-1 := by
      simp [z,slimShort,(ss j).mp hj,all j hj]
    have sm : (∑j∈sel,z j)=r*(y-1) := calc
      _ = ∑_j∈sel,(y-1) := sum_congr rfl zEq
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sr]
    have sc : (∑j∈sel,min t (z j))=r*min t (y-1) := calc
      _ = ∑_j∈sel,min t (y-1) := sum_congr rfl (fun j hj=>congrArg (min t) (zEq j hj))
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sr]
    have split := sel.sum_add_sum_compl z
    have massRest : ds.sum-f-g-r*(y-1) ≤ ∑j∈selᶜ,z j := by rw [sm] at split;omega
    have clip := clips (t:=t) selᶜ z yp (fun j _ => (Nat.sub_le _ _).trans (cy j)) massRest
    have scSplit := sel.sum_add_sum_compl (fun j=>min t (z j))
    rw [sc] at scSplit
    omega
  push Not at all
  obtain ⟨i,hi,hiK⟩ := all
  have iR : i.val < r := (ss i).mp hi
  have cK : caps i < y := lt_of_le_of_ne (cy i) hiK
  have zB (j : Fin w) : z j ≤ y-1 := by
    by_cases hj : j.val < r
    · have J := cy j
      simp only [z,slimShort,ite_eq_left hj];omega
    have IJ : i < j := by exact show i.val < j.val from by omega
    have J := mono i j IJ
    simp only [z,slimShort,ite_eq_right hj,Nat.sub_zero];omega
  have hy : 1 < y := by have := pos i;omega
  have clip := clips (t:=t) (univ:Finset (Fin w)) z (by omega : 0 < y-1)
    (fun j _ => zB j) (by omega : ds.sum-f-g ≤ ∑j,z j)
  exact (B hy (by omega)).trans (Nat.add_le_add_left clip _)

#print axioms budget_cut
end
end KiwiLean.S0047.FiniteCore.Twist
