import KiwiLean.R404.RingRoughPaintRims

/-! Place the gate lines, then the outer shell, then all painted
squares. Almost sure axis separation and the two countable exceptions
ensure that none of the later cuts displaces an earlier one. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {γ e δ a : ℝ} {k m : ℕ} {y : Tuple k} {z : ℝ × ℝ}

def outerRadius (e : ℝ) (n : ℕ) := microRadius e (meshRadius n)

theorem outer_rate (ep : 0 < e) : Slope (fun n => (outerRadius e n:ℤ)) e := by
  apply (thickness_rate ep).congr'
  filter_upwards [(mesh_big.const_mul_atTop ep).eventually (eventually_ge_atTop (1:ℝ))] with n big
  simp only [outerRadius,microRadius,thickness,max_eq_right ((Nat.one_le_floor_iff _).mpr big)]

def shellLevels (γ e a : ℝ) (z : ℝ × ℝ) :=
  range (faceLevel (V:=axial z) γ e) ∪ ⋃ m : ℕ, range (gateLevel (z:=z) γ a m)

theorem shell_countable (γ e a : ℝ) (z : ℝ × ℝ) : (shellLevels γ e a z).Countable :=
  (countable_range _).union (countable_iUnion fun _ => countable_range _)

theorem frame_lines (gp : 0 < γ) (ep : 0 < e) (ap : 0 < a) (dp : 0 < δ)
    (mp : 4 ≤ m) (j : Fin k)
    (safe : SafeAxis γ e (y j)) (free : a ∉ badWidths γ e (y j))
    (ne : FacesApart γ δ (coords y))
    (off : FacesAvoid γ δ (coords y) (shellLevels γ e a (y j))) :
    let c := fun n => points γ n y j
    ∃ L, MovingSteps L c (gateWidth a m) ∧ Stamped L (box c (outerRadius e)) ∧
      ∀ i, Stamped L (box (fun n => points γ n y i) (thickness δ)) := by
  let G := gateSystem gp ap mp free
  let U := faceSystem gp (outer_rate ep) safe.1
  let J := faceSystem gp (thickness_rate dp) ne
  let L := U.extend (G.extend baseLines)
  let c := fun n => points γ n y j
  have x : (y j).1 ∈ axial (y j) := by simp [axial]
  have z : (y j).2 ∈ axial (y j) := by simp [axial]
  refine ⟨J.extend L,?_,?_,coords_box L gp dp ne⟩
  · have step (i : ↥(axial (y j)) × ℤ) : ExactCut (J.extend L) (G.line i) := by
      refine ⟨G.loc i,?_⟩
      rw [J.old L (x:=G.loc i) (fun q eq => off q (.inr (mem_iUnion.mpr ⟨m,i,eq.symm⟩)))]
      unfold L
      rw [U.old _ (x:=G.loc i) (fun q => (gate_off safe free mp i q).symm)]
      have eq := (G.exact_at baseLines i).same
      rwa [(G.rate i).grade_eq] at eq
    exact fun q => ⟨(step (⟨_,x⟩,q)).tracks,(step (⟨_,z⟩,q)).tracks⟩
  have cuts : U.Draws (box c (outerRadius e)) := by
    simp only [Insertion.Draws,box,single,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨⟨(⟨_,x⟩,false),rfl⟩,⟨(⟨_,x⟩,true),rfl⟩,⟨(⟨_,z⟩,false),rfl⟩,⟨(⟨_,z⟩,true),rfl⟩⟩
  intro d hd f hf
  obtain ⟨i,rfl⟩ := cuts d hd f hf
  refine ⟨U.loc i,?_⟩
  rw [J.old L (x:=U.loc i) (fun q eq => off q (.inl ⟨i,eq.symm⟩))]
  have eq := (U.exact_at (G.extend baseLines) i).same
  rwa [(U.rate i).grade_eq] at eq

#print axioms frame_lines
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
