import KiwiLean.R404.RingRoughRowBudget
import KiwiLean.R404.RingAngularIntervalCover
import KiwiLean.R404.RingSignedSpareBK

/-! A continuum of possible three-arm starting positions is covered by
one finite row. Both mixed and monochromatic witnesses are included. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Finset MeasureTheory Real Cardy Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open KiwiLean.R404.RingTransfer

def tripleAt {V : Set Site} (D : Pointed V) (t r b : ℝ) : Set Config :=
  let A := arm V (D.tipDist t) r b
  Shore.rimSignedSpare A A

def triplePatch {V : Set Site} (D : Pointed V) (a w r b : ℝ) : Set Config :=
  {ω | ∃ t ∈ Icc a (a+w), ω ∈ D.tripleAt t r b}

theorem triple_event_mono {A B C E : Set Config} (sub : A ⊆ B) (inc : C ⊆ E) :
    Shore.rimSignedSpare A C ⊆ Shore.rimSignedSpare B E := by
  have one : Shore.rimWhiteSpare A C ⊆ Shore.rimWhiteSpare B E :=
    union_subset_union (inter_subset_inter (disjointColorOccurrence_mono sub inc) (preimage_mono sub))
      (disjointColorOccurrence_mono (disjointColorOccurrence_mono sub sub) inc)
  exact union_subset_union one (preimage_mono one)

theorem triple_grid_bound {V : Set Site} (D : Pointed V) (fin : V.Finite)
    {a b w r h B η : ℝ} (wb : w ≤ b) (hp : 0 < h) (small : r ≤ h/2)
    {m : ℕ} (mp : 0 < m) (span : w ≤ (m:ℝ)*h)
    (marks : ∀ j < m, gridMark a h j ∈ Icc a (a+w))
    (budget : (∑ j ∈ range m, D.capPrice a h {x | b ≤ D.tipDist a x} j) ≤ B)
    (cheap : ∀ t, (siteLaw critical).real (arm V (D.tipDist t) h b) ≤ η)
    (ep : 0 ≤ η) :
    (siteLaw critical).real (D.triplePatch a w r (3*b)) ≤ 4*(B*η) := by
  let μ := siteLaw critical
  let F := {x | b ≤ D.tipDist a x}
  let A := fun j => roomPortCross V {x | D.tipDist (gridMark a h j) x ≤ h} F
  let C := fun j => roomPortCross V {x | D.tipDist (gridMark a h j) x ≤ h}
    {x | b ≤ D.tipDist (gridMark a h j) x}
  let E := fun j => Shore.rimSignedSpare (A j) (C j)
  have cover : D.triplePatch a w r (3*b) ⊆ ⋃ j ∈ range m, E j := by
    rintro ω ⟨t,ht,hit⟩
    obtain ⟨j,hj,near⟩ := interval_grid_cover a hp m mp ht.1
      (ht.2.trans (add_le_add le_rfl span))
    refine mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,?_⟩
    have sub : arm V (D.tipDist t) r (3*b) ⊆ A j ∩ C j := by
      rintro ν ⟨x,y,hx,hy,path⟩
      have start : D.tipDist (gridMark a h j) x ≤ h := by
        have shift := D.shift_tip_bound x (gridMark a h j) t
        rw [abs_sub_comm] at shift
        linarith only [hx,shift,near,small]
      have move : |a-t| ≤ w := abs_le.mpr ⟨by linarith [ht.2],by linarith only [ht.1,ht.2]⟩
      have move' : |gridMark a h j-t| ≤ w := by
        have good := marks j hj
        rw [abs_le]
        constructor <;> linarith only [ht.1,ht.2,good.1,good.2]
      have far : b ≤ D.tipDist a y := by
        linarith only [D.shift_tip_bound y t a,hy,move,wb,abs_nonneg (a-t)]
      have far' : b ≤ D.tipDist (gridMark a h j) y := by
        linarith only [D.shift_tip_bound y t (gridMark a h j),hy,move',wb,abs_nonneg (a-t),move]
      exact ⟨⟨x,start,y,far,path⟩,⟨x,start,y,far',path⟩⟩
    exact triple_event_mono (sub.trans inter_subset_left) (sub.trans inter_subset_right) hit
  have price (j : ℕ) : μ.real (E j) ≤ 4*(D.capPrice a h F j*η) := by
    have low : μ.real (C j) ≤ η := by
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (cheap (gridMark a h j))
      rintro ν ⟨x,hx,y,hy,path⟩
      exact ⟨x,y,hx,hy,path⟩
    refine le_trans (Shore.signed_spare_BK (A:=A j) (C:=C j) fin (roomPortCross_reads ..)
      (roomPortCross_reads ..) (roomPortCross_increasing ..) (roomPortCross_increasing ..)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low measureReal_nonneg)
      (by norm_num)
  calc
    _ ≤ μ.real (⋃ j ∈ range m, E j) := measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ j ∈ range m, μ.real (E j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range m, 4*(D.capPrice a h F j*η) := sum_le_sum (fun j _ => price j)
    _ ≤ _ := by
      rw [← mul_sum,← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right budget ep) (by norm_num)

#print axioms triple_grid_bound
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
