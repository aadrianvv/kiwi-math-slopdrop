import KiwiLean.R404.ThreeProjection
import KiwiLean.R404.TriangularCylinderBK
import KiwiLean.R404.Dec24NolinPhysicalSquares

/-! # Disjoint witnesses for excursions of a simple triangular path -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection

open Set MeasureTheory

/-- A walk within U with displacement at least r/2 on one axis. -/
def largeWalk (U : Set Site) (r : ℤ) : Set Config :=
  {ω | ∃ a b : Site, Walk (openSites ω ∩ U) a b ∧
    (r ≤ 2*|a.1-b.1| ∨ r ≤ 2*|a.2-b.2|)}

theorem largeWalk_reads (U : Set Site) (r : ℤ) : ReadsColors U (largeWalk U r) := by
  have fwd {ω ν : Config} (h : EqOn ω ν U) (E : ω ∈ largeWalk U r) : ν ∈ largeWalk U r := by
    obtain ⟨a,b,W,d⟩ := E
    refine ⟨a,b,W.mono ?_,d⟩
    exact fun _ hz => ⟨(h hz.2).symm.trans hz.1,hz.2⟩
  exact fun _ _ h => ⟨fwd h,fwd h.symm⟩

theorem largeWalk_increasing (U : Set Site) (r : ℤ) : IncreasingColors (largeWalk U r) := by
  rintro ω ν ⟨a,b,W,d⟩ h
  refine ⟨a,b,W.mono ?_,d⟩
  exact fun z hz => ⟨h z hz.1,hz.2⟩

theorem largeWalk_bk (p : Set.Icc (0 : ℝ) 1) {U : Set Site} (fin : U.Finite)
    (r : ℤ) (k : ℕ) :
    (siteLaw p).real (repeatedColorOccurrence (largeWalk U r) k) ≤
      (siteLaw p).real (largeWalk U r) ^ k :=
  siteLaw_BK_repeated p fin (largeWalk_reads U r) (largeWalk_increasing U r) k

#print axioms largeWalk_bk

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
