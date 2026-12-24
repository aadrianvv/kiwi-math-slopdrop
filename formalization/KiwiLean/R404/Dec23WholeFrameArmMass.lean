import KiwiLean.R404.Dec23TerminalCellArea
import KiwiLean.R404.Dec23SpatialTestCount
/-! Honest stochastic domination of the *entire* mass of distinct
diameter-qualified components, not a supplied upper on their number.
The physical two-point arm sum gives the required uniform integrability. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

theorem member_has_true_axial_arm {U:Set Site}{ω:Config}(op:U⊆openSites ω){x z:Site}
    {r:ℝ}{L:ℕ}(range:2*(L:ℝ)≤r)(large:pieceSpans U x (2*r))(mem:z∈sitePiece U x):
    ω∈fullPlaneArm z L:=by
  obtain ⟨a,A,b,B,diam⟩:=large
  have far:r≤dist (equilateral z) (equilateral a) ∨ r≤dist (equilateral z) (equilateral b):=by
    rcases le_or_gt r (dist (equilateral z) (equilateral a)) with yes|no
    · exact Or.inl yes
    · right
      have H:=dist_triangle (equilateral a) (equilateral z) (equilateral b)
      rw [dist_comm (equilateral a) (equilateral z)] at H
      linarith only [no,H,diam]
  have pay {y:Site}(h:y∈sitePiece U x)(f:r≤dist (equilateral z) (equilateral y)):ω∈fullPlaneArm z L:=by
    refine ⟨y,?_,(mem.symm.trans h).mono op⟩
    exact_mod_cast (show (L:ℝ)≤(latticeDist z y:ℝ) from by linarith only [range,f,@point_to_axial_radius z y])
  exact far.elim (pay A) (pay B)

theorem true_total_area_le_arm_count (W A:Finset Site)(ω:Config){U:Set Site}(op:U⊆openSites ω)
    {r:ℝ}{L:ℕ}(range:2*(L:ℝ)≤r)(large:∀x∈A,pieceSpans U x (2*r))
    (distinct:∀x∈A,∀y∈A,x≠y→¬Walk U x y):
    (∑x∈A,((W.filter (fun z=>z∈sitePiece U x)).card:ℝ))≤(fullPlaneArmCount W L ω:ℝ):=by
  have count (x:Site):((W.filter (fun z=>z∈sitePiece U x)).card:ℝ)=
      ∑z∈W,if z∈sitePiece U x then (1:ℝ) else 0:=by rw [←Finset.sum_filter];simp
  simp_rw [count]
  rw [Finset.sum_comm,fullPlaneArmCount_cast_eq_sum]
  apply Finset.sum_le_sum
  intro z _
  let Y:=A.filter fun x=>z∈sitePiece U x
  have fibre:(∑x∈A,if z∈sitePiece U x then (1:ℝ) else 0)=(Y.card:ℝ):=by rw [←Finset.sum_filter];simp [Y]
  rw [fibre]
  by_cases hit:Y.Nonempty
  · obtain ⟨x,hx⟩:=hit
    obtain ⟨xa,xz⟩:=Finset.mem_filter.mp hx
    rw [Set.indicator_of_mem (member_has_true_axial_arm op range (large x xa) xz)]
    have one:Y.card≤1:=Finset.card_le_one.mpr (fun a ha b hb=>by
      obtain ⟨aa,az⟩:=Finset.mem_filter.mp ha
      obtain ⟨ba,bz⟩:=Finset.mem_filter.mp hb
      by_contra neq
      exact distinct a aa b ba neq (az.trans bz.symm))
    exact_mod_cast one
  · rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty,Nat.cast_zero]
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) _

#print axioms member_has_true_axial_arm
#print axioms true_total_area_le_arm_count
end KiwiLean.R404.Triangular.RecordCross
end

