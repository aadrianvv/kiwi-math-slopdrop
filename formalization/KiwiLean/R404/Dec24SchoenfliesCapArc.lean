import Schoenflies.ModelCurve
import Schoenflies.JordanClosed

/-! Return arc on the left, top (or bottom), and right of a rectangle.
Its geometric membership and simple-arc property are explicit for
arbitrary unequal endpoint heights. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Schoenflies

def capArc (L R a b H : ℝ) : Set Plane :=
  (segment ℝ (Plane.mk L a) (Plane.mk L H) ∪ segment ℝ (Plane.mk L H) (Plane.mk R H)) ∪
    segment ℝ (Plane.mk R H) (Plane.mk R b)

theorem mem_capArc {L R a b H : ℝ} {x : Plane} : x ∈ capArc L R a b H ↔
    (x 0=L ∧ x 1∈segment ℝ a H) ∨ (x 1=H ∧ x 0∈segment ℝ L R) ∨
    (x 0=R ∧ x 1∈segment ℝ H b) := by
  simp only [capArc,mem_union,mem_segment_vert,mem_segment_horiz,or_assoc]

private theorem eq_mk_of_coords {x : Plane} {a b : ℝ} (ha : x 0=a) (hb : x 1=b) :
    x = Plane.mk a b := by
  ext i; fin_cases i <;> simp [ha,hb]

theorem capArc_isArcBetween {L R a b H : ℝ} (hLR : L ≠ R) (ha : a ≠ H) (hb : H ≠ b) :
    IsArcBetween (capArc L R a b H) (Plane.mk L a) (Plane.mk R b) := by
  have p1 : Plane.mk L a ≠ Plane.mk L H := fun eq => ha (congrArg (fun x : Plane => x 1) eq)
  have p2 : Plane.mk L H ≠ Plane.mk R H := fun eq => hLR (congrArg (fun x : Plane => x 0) eq)
  have p3 : Plane.mk R H ≠ Plane.mk R b := fun eq => hb (congrArg (fun x : Plane => x 1) eq)
  refine ((isArcBetween_segment p1).concatenate (isArcBetween_segment p2) (fun z hz hw => ?_)).concatenate
    (isArcBetween_segment p3) ?_
  · exact eq_mk_of_coords (mem_segment_vert.mp hz).1 (mem_segment_horiz.mp hw).1
  · intro z hz hw
    rcases hz with hz|hz
    · exact (hLR ((mem_segment_vert.mp hz).1.symm.trans (mem_segment_vert.mp hw).1)).elim
    · exact eq_mk_of_coords (mem_segment_vert.mp hw).1 (mem_segment_horiz.mp hz).1

theorem capArc_top_mem {L R a b H x : ℝ} (hx : x ∈ segment ℝ L R) : Plane.mk x H ∈ capArc L R a b H :=
  mem_capArc.mpr (Or.inr (Or.inl ⟨rfl,hx⟩))

theorem capArc_coord0 {L R a b H : ℝ} (hLR : L ≤ R) {p : Plane} (hp : p∈capArc L R a b H) :
    L ≤ p 0 ∧ p 0 ≤ R := by
  rcases mem_capArc.mp hp with ⟨h,_⟩|⟨_,h⟩|⟨h,_⟩
  · rw [h]; exact ⟨le_rfl,hLR⟩
  · rw [segment_eq_Icc hLR] at h; exact h
  · rw [h]; exact ⟨hLR,le_rfl⟩

theorem capArc_coord1_upper {L R a b H M : ℝ} (ha : M ≤ a) (hb : M ≤ b) (haH : a ≤ H) (hbH : b ≤ H)
    {p : Plane} (hp : p∈capArc L R a b H) : M ≤ p 1 ∧ p 1 ≤ H := by
  rcases mem_capArc.mp hp with ⟨_,h⟩|⟨h,_⟩|⟨_,h⟩
  · rw [segment_eq_Icc haH] at h; exact ⟨ha.trans h.1,h.2⟩
  · rw [h]; exact ⟨ha.trans haH,le_rfl⟩
  · rw [segment_symm,segment_eq_Icc hbH] at h; exact ⟨hb.trans h.1,h.2⟩

theorem capArc_coord1_lower {L R a b H M : ℝ} (ha : a ≤ M) (hb : b ≤ M) (haH : H ≤ a) (hbH : H ≤ b)
    {p : Plane} (hp : p∈capArc L R a b H) : H ≤ p 1 ∧ p 1 ≤ M := by
  rcases mem_capArc.mp hp with ⟨_,h⟩|⟨h,_⟩|⟨_,h⟩
  · rw [segment_symm,segment_eq_Icc haH] at h; exact ⟨h.1,h.2.trans ha⟩
  · rw [h]; exact ⟨le_rfl,haH.trans ha⟩
  · rw [segment_eq_Icc hbH] at h; exact ⟨h.1,h.2.trans hb⟩

#print axioms capArc_isArcBetween
#print axioms capArc_coord1_upper
#print axioms capArc_coord1_lower
end KiwiLean.R404.GPSArc
end
