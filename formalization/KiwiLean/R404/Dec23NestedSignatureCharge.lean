import KiwiLean.R404.Dec23FixedCellArmGate
import KiwiLean.R404.Dec23SignedComponentCount
/-! If the footprint of one actual macroscopic component is contained
in the footprint of a different one, its *entire* observed physical mass
is charged to the same sitewise signed error. This pays for invisible
nested signatures of an ordinary finite-terminal connectivity oracle. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

theorem nested_cells_charge_site {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{x y z:Site}
  {s t:ℕ}{r:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
  (buf:cellBuffer frame z r)(X:pieceSpans (thresholdBoard frame p v) x (2*r))
  (Y:pieceSpans (thresholdBoard frame p v) y (2*r))(distinct:¬Walk (thresholdBoard frame p v) x y)
  (mem:z∈sitePiece (thresholdBoard frame p v) x)
  (hit:meetsAxialCell (thresholdBoard frame p v) y z s)
  {G:Prop}(gate:(v∈siteArmFlag critical r z→G) ∧ (G→v∈siteArmFlag critical (r/2) z)):
  v∈flippedArmFlag p critical r z ∨ v∈flippedArmFlag p critical (r/2) z ∨ v∈shiftedCrowdFlag p s t z:=by
  by_cases g:G
  · have notin:z∉sitePiece (thresholdBoard frame p v) y:=fun h=>distinct (mem.trans h.symm)
    rcases (two_sign_gate_assignment sp st room buf Y gate).2 ⟨⟨g,hit⟩,notin⟩ with bad|bad
    · exact Or.inr (Or.inl bad)
    · exact Or.inr (Or.inr (crowd_to_shifted_labels bad))
  · exact Or.inl ((two_sign_gate_assignment sp st room buf X gate).1 ⟨mem,fun h=>g h.1⟩)

theorem nested_cells_charge_mass (W:Finset Site){frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{x y:Site}
    {s t:ℕ}{r:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(X:pieceSpans (thresholdBoard frame p v) x (2*r))
    (Y:pieceSpans (thresholdBoard frame p v) y (2*r))(distinct:¬Walk (thresholdBoard frame p v) x y)
    (G:Site→Prop)(gate:∀z∈W,(v∈siteArmFlag critical r z→G z) ∧ (G z→v∈siteArmFlag critical (r/2) z))
    (nested:∀z∈W,z∈sitePiece (thresholdBoard frame p v) x→meetsAxialCell (thresholdBoard frame p v) y z s):
    ((W.filter (fun z=>z∈sitePiece (thresholdBoard frame p v) x)).card:ℝ)≤
      flippedSiteCount W p critical r v + flippedSiteCount W p critical (r/2) v + crowdedSiteCount W p s t v:=by
  let J:=fun S:Set ArmLabels=>S.indicator (fun _=>(1:ℝ)) v
  have nn (S:Set ArmLabels):0≤J S:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  have cs:((W.filter (fun z=>z∈sitePiece (thresholdBoard frame p v) x)).card:ℝ)=
      ∑z∈W,if z∈sitePiece (thresholdBoard frame p v) x then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_one]
  rw [cs];unfold flippedSiteCount crowdedSiteCount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z wz
  let A:=flippedArmFlag p critical r z
  let B:=flippedArmFlag p critical (r/2) z
  let C:=shiftedCrowdFlag p s t z
  change _≤J A+J B+J C
  split_ifs with h
  · rcases nested_cells_charge_site sp st room (buf z wz) X Y distinct h (nested z wz h) (gate z wz) with a|b|c
    · have eq:J A=1:=Set.indicator_of_mem a _;linarith only [eq,nn B,nn C]
    · have eq:J B=1:=Set.indicator_of_mem b _;linarith only [eq,nn A,nn C]
    · have eq:J C=1:=Set.indicator_of_mem c _;linarith only [eq,nn A,nn B]
  · exact add_nonneg (add_nonneg (nn A) (nn B)) (nn C)

#print axioms nested_cells_charge_site
#print axioms nested_cells_charge_mass
end KiwiLean.R404.Triangular.RecordCross
end
