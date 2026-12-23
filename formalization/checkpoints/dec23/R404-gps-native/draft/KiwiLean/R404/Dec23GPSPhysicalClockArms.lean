import KiwiLean.R404.Dec23GPSClockLandingOrder
import KiwiLean.R404.Dec23GPSLocalCyclicArms
import KiwiLean.R404.Dec23GPSPhysicalPivotExtraction
import KiwiLean.R404.TriangularArmTranslation

/-! Every full-vs-cutoff guarded discrepancy produces the *literal*
single-hex alternating event of the physical four-arm clock in one
admissible intermediate coloring, located at a changed site and stopped
within the prescribed finite radius. The central site is never read. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open PlaneCell

variable {w : Config} {i : Site} {t : ℕ}

def CyclicRays.ray (W : CyclicRays w i t) (n : Fin 4) :
    Ray w (Clock.parityColor true n) i (starRay i (quadTags W.a W.j W.b W.k n)) t := by
  fin_cases n
  · exact W.whiteA
  · exact W.blackJ
  · exact W.whiteB
  · exact W.blackK

theorem Ray.disjoint_colors {a b : Site} {c d : Bool} (A : Ray w c i a t) (B : Ray w d i b t) (ne : c≠d) :
    Disjoint A.region B.region := disjoint_left.mpr fun z za zb => ne ((A.good z za).2.1.symm.trans (B.good z zb).2.1)

theorem CyclicRays.disjoint (W : CyclicRays w i t) {a b : Fin 4} (ne : a≠b) :
    Disjoint (W.ray a).region (W.ray b).region := by
  fin_cases a <;> fin_cases b <;> first
  | exact (ne rfl).elim
  | exact W.whites
  | exact W.whites.symm
  | exact W.blacks
  | exact W.blacks.symm
  | apply Ray.disjoint_colors;decide

def physicalArms (i : Site) (t : ℕ) (w : Config) : Prop :=
  ∃ A : Clock.Threads (shiftConfig i w) {z | latticeDist 0 z=t}, ∀n, A.region n ⊆ boxAround 0 t

theorem CyclicRays.to_clock (W : CyclicRays w i t) : physicalArms i t w := by
  have ne : W.a≠W.b := by
    intro same
    exact disjoint_left.mp W.whites W.whiteA.walk.1 (by simpa only [same] using W.whiteB.walk.1)
  obtain ⟨s,order⟩:=clock_order ne W.forward W.backward
  let rays (n : Fin 4) := W.ray (s+n)
  let regions (n : Fin 4) : Set Site := {z | i+z∈(rays n).region}
  have move (z : Site) : latticeDist 0 (-i+z)=latticeDist i z := by
    simpa only [neg_add_cancel] using latticeDist_add_left (-i) i z
  have bound (n : Fin 4) {z : Site} (hz : z∈regions n) : z∈boxAround 0 t := by
    change latticeDist 0 z≤t
    simpa only [neg_add_cancel_left] using (move (i+z)).trans_le
      (show latticeDist i (i+z)≤t from ((rays n).good _ hz).2.2)
  refine ⟨⟨clockDir W.a W.j W.b W.k s,order,Clock.parityColor true s,regions,?_,?_,?_⟩,fun n _ h => bound n h⟩
  · intro j k jk
    exact disjoint_left.mpr (fun _ a b => disjoint_left.mp (W.disjoint (fun e => jk (add_left_cancel e))) a b)
  · intro n z hz
    obtain ⟨off,col,_⟩ := (rays n).good (i+z) hz
    exact ⟨fun eq => off (eq ▸ add_zero _),col.trans (rotate_color s n)⟩
  · intro n
    refine ⟨-i+(rays n).target,(move _).trans (rays n).far,?_⟩
    have H := (rays n).walk.add_left (-i) (V:=regions n) (fun u hu => by
      change i+(-i+u)∈(rays n).region;simpa only [add_neg_cancel_left] using hu)
    have S := clock_to_star i (quadTags W.a W.j W.b W.k (s+n))
    rw [← S,neg_add_cancel_left] at H
    exact H

theorem physical_pivot {D A B : Set Site} {i : Site} {w : Config} {t : ℕ} (ht : 2≤t)
    (room : boxAround i (t+1) ⊆ D) (away : Disjoint (boxAround i (t+1)) (A∪B))
    (yes : connects D A B (Function.update w i true)) (no : ¬connects D A B (Function.update w i false)) :
    physicalArms i t w := (protected_cyclic_pivot ht room away yes no).some.to_clock

end KiwiLean.R404.Triangular.GPSLocal
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSQuad Metric

theorem true_guarded_alternating {R r : ℝ} (rp : 0<R) (pos : 0<r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    {t : ℕ} (pt : 2≤t) (fine : (4/3 + 2*((t+1:ℕ):ℝ))/R < r/2)
    (a b : Config) (crossA : crossed (region R a) Q) (noB : ¬almostCrossed (region R b) r Q) :
    ∃ i∈around rp Q, a i≠b i ∧ ∃ w : Config, (∀j,w j=a j ∨ w j=b j) ∧ physicalArms i t w := by
  have small : (4/3:ℝ)/R<r := by
    refine lt_trans (lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ rp.le) fine) (half_lt_self pos)
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨i,ii,uncollared,ne,w,hw,p⟩ := protected_event_flip rp pos Q sep (tubeEvent R r Q)
    (discrete_of_crossed rp small Q) (tube_of_discrete rp Q) a b crossA noB
  obtain ⟨lo,hi⟩ := protected_box rp ii uncollared fine
  obtain ⟨yes,no⟩ := oriented_pivot p
  exact ⟨i,ii,ne,w,hw,physical_pivot pt lo hi yes no⟩

#print axioms true_guarded_alternating
end KiwiLean.R404.Triangular.GPSPlane
