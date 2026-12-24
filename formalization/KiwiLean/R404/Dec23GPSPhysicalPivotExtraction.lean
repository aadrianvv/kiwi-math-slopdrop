import KiwiLean.R404.Dec23GPSLocalTilePath
import KiwiLean.R404.Dec23GPSLocalTubeFlip

/-! A true macroscopic discrepancy in the guarded physical triangular
mosaic forces an omitted changed site with two open and two closed
disjoint arms in a single admissible intermediate coloring. All scales
are explicit in physical units. Alternating landing circuits and a
probability upper bound are separate issues, not assumed or asserted. -/
noncomputable section
open Real Set TopologicalSpace Filter Metric MeasureTheory Function
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSQuad GPSLocal Pivotal

theorem protected_box {R r : ℝ} (rp : 0<R) {Q : Quad Plane} {i : Site} (inside : i∈around rp Q)
    (uncollared : ¬tile R i ⊆ collar Q r) {k : ℕ} (size : (4/3 + 2*(k:ℝ))/R < r/2) :
    boxAround i k ⊆ frame R r Q ∧ Disjoint (boxAround i k) (endTiles R Q false ∪ endTiles R Q true) := by
  obtain ⟨p,pr,pi⟩ : (rectangle Q ∩ tile R i).Nonempty := by
    simpa only [around,Set.Finite.mem_toFinset,mem_ofPred_eq] using inside
  have rpos : 0<r := by
    have hp : 0 < (4/3+2*(k:ℝ))/R := by positivity
    linarith only [size,hp]
  have close {j : Site} (inj : j∈boxAround i k) {u z : Plane} (uj : u∈tile R j) (zi : z∈tile R i) :
      dist u z<r/2 := by
    have le : (latticeDist i j:ℝ) ≤ k := by exact_mod_cast (show latticeDist i j≤k from inj)
    exact (cell_span rp uj zi).trans_lt ((div_le_div_of_nonneg_right (by gcongr) rp.le).trans_lt size)
  refine ⟨fun j hj u hu => mem_thickening_iff.mpr ⟨p,pr,(close hj hu pi).trans (half_lt_self rpos)⟩,?_⟩
  refine disjoint_left.mpr (fun j hj e => uncollared ?_)
  rcases e with ⟨z,left,zj⟩|⟨z,right,zj⟩
  · intro u ui
    exact Or.inl (mem_thickening_iff.mpr ⟨z,left,(dist_comm _ _).trans_lt (close hj zj ui)⟩)
  · intro u ui
    exact Or.inr (mem_thickening_iff.mpr ⟨z,right,(dist_comm _ _).trans_lt (close hj zj ui)⟩)

theorem oriented_pivot {D A B : Set Site} {i : Site} {w : Config}
    (p : w∈pivotal {v | connects D A B v} i) :
    connects D A B (Function.update w i true) ∧ ¬connects D A B (Function.update w i false) := by
  let L := Function.update w i false
  let H := Function.update w i true
  let E := connects D A B
  have mono : E L → E H := by
    rintro ⟨a,ma,b,mb,W⟩
    refine ⟨a,ma,b,mb,W.mono (inter_subset_inter ?_ Subset.rfl)⟩
    intro j lj
    by_cases h : j=i
    · subst j; simp [H,openSites]
    · simpa only [L,H,openSites,mem_ofPred_eq,Function.update_of_ne h] using lj
  have apart : ¬(E L ↔ E H) := by
    change ¬(E w ↔ E (flipAt i w)) at p
    cases wi : w i with
    | false =>
      have l : L=w := by simpa only [wi] using Function.update_eq_self (f:=w) i
      have h : H=flipAt i w := by
        funext j;by_cases e : j=i
        · subst j;simp [H,flipAt,wi]
        · simp [H,flipAt,e]
      simpa only [l,h] using p
    | true =>
      have h : H=w := by simpa only [wi] using Function.update_eq_self (f:=w) i
      have l : L=flipAt i w := by
        funext j;by_cases e : j=i
        · subst j;simp [L,flipAt,wi]
        · simp [L,flipAt,e]
      exact fun e => p (by simpa only [l,h] using e.symm)
  exact ⟨by by_contra n;exact apart ⟨mono,fun h => (n h).elim⟩,
    fun l => apart ⟨mono,fun _ => l⟩⟩

theorem true_guarded_four {R r : ℝ} (rp : 0<R) (pos : 0<r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    {t : ℕ} (pt : 2≤t) (fine : (4/3 + 2*((t+1:ℕ):ℝ))/R < r/2)
    (a b : Config) (crossA : crossed (region R a) Q) (noB : ¬almostCrossed (region R b) r Q) :
    ∃ i∈around rp Q, a i≠b i ∧ ∃ w : Config, (∀j,w j=a j ∨ w j=b j) ∧
      (∃ L H : OpenFlank (Function.update w i false) i t, Disjoint L.region H.region) ∧
      TwoClosedArms (Function.update w i false) i 2 t := by
  have small : (4/3:ℝ)/R<r := by
    refine lt_trans (lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ rp.le) fine) (half_lt_self pos)
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨i,ii,uncollared,ne,w,hw,p⟩ := protected_event_flip rp pos Q sep (tubeEvent R r Q)
    (discrete_of_crossed rp small Q) (tube_of_discrete rp Q) a b crossA noB
  obtain ⟨lo,hi⟩ := protected_box rp ii uncollared fine
  obtain ⟨yes,no⟩ := oriented_pivot p
  exact ⟨i,ii,ne,w,hw,protected_pivot_arms pt lo hi yes no⟩

#print axioms true_guarded_four
end KiwiLean.R404.Triangular.GPSPlane
