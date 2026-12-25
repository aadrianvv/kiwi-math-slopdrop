import KiwiLean.R404.RingRoughCoupledSharp

/-! None of the conditioning events reads a single marked colour, even
in the presence of the other marks. The two exterior tests are
cylinders before any painting is performed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

theorem radial_away {R : ℝ} (rp : 0 < R) (s : ℕ) :
    ReadsColors ({x | euclideanRadius x < R+2} \ {(0:Site)}) (Rim.radial R s) := by
  have move {u v : Config} (eq : EqOn u v ({x | euclideanRadius x < R+2} \ {(0:Site)}))
      (yes : u ∈ Rim.radial R s) : v ∈ Rim.radial R s := by
    obtain ⟨A⟩ := yes
    refine ⟨{ A with color := ?_, lastColor := ?_ }⟩
    · intro i x hx
      obtain ⟨inside,out⟩ := A.sub i hx
      have near : euclideanRadius x < R := inside
      have nz : x ≠ 0 := by
        rintro rfl
        exact out (by simp [boxAround,latticeDist_self])
      exact (eq (x:=x) ⟨by change euclideanRadius x < R+2; linarith,nz⟩).symm.trans (A.color i x hx)
    intro i
    have low : euclideanRadius (A.last i) < R := (A.sub i (A.path i).target_mem).1
    have near : euclideanRadius (A.exit i) < R+2 := by
      linarith only [low,adjacent_euclideanRadius_le (A.edge i)]
    have nz : A.exit i ≠ 0 := by
      intro h
      have p := A.far i
      rw [h,euclideanRadius_zero] at p
      exact rp.not_ge p
    exact (eq (x:=A.exit i) ⟨near,nz⟩).symm.trans (A.lastColor i)
  exact fun _ _ e => ⟨move e,move e.symm⟩

theorem rings_away {R : ℝ} (rp : 0 < R) {L : ℕ} (size : 2*(R+2) ≤ L)
    (s : ℕ) (A : Finset Site) (sep : Spaced A (2*L+1)) :
    ReadsColors (disks L A \ (A:Set Site)) (Rim.rings R s A) := by
  intro u v eq
  apply forall₂_congr
  intro i hi
  apply radial_away rp
  intro x hx
  have near : (siteRadius x:ℝ) ≤ L := (latticeRadius_le_twice_euclidean x).trans (by
    linarith only [size,show euclideanRadius x < R+2 from hx.1])
  have close : latticeDist i (i+x) ≤ L := by
    rw [origin_dist_moved]
    exact mem_boxAround_zero.mpr (Nat.cast_le.mp near)
  have miss : i+x ∉ A := by
    intro hit
    have ne : i ≠ i+x := fun h => hx.2 (add_left_cancel (h.symm.trans (add_zero i).symm))
    have far := sep i hi _ hit ne
    omega
  exact eq (x:=i+x) ⟨mem_iUnion₂.mpr ⟨i,hi,close⟩,miss⟩

theorem before_paint_reads (A : Finset Site) (r t : ℕ) (S : Finset Index)
    (B : Finset Site) (γ p : ℝ) (n : ℕ) :
    ReadsColors ((touch S p n : Set Site) ∪ disks t A)
      (guard S B γ p n ∩ crossings A r t) := by
  intro w v eq
  apply and_congr
  · apply touch_reads
    intro z hz
    simp only [mask,eq (Or.inl hz)]
  apply forall₂_congr
  intro i hi
  apply spans_congr
  intro z hz
  exact eq (x:=i+z) (Or.inr (mem_iUnion₂.mpr ⟨i,hi,(origin_dist_moved i z).trans_le hz.1⟩))

#print axioms rings_away
#print axioms before_paint_reads
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
