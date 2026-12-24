import KiwiLean.R404.Dec23TerminalCellArea
import KiwiLean.R404.Dec23SignedOccupationCost
/-! Genuine ordinary TWO-terminal read for signed cluster areas. Counted
critical root sites, rather than a presupposed matching of moving clusters,
select one moving component. Every ambiguity at an old root is paid by
the very same three original Bernoulli discrepancies. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def cleanArmSite (p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ)(v:ArmLabels)(z:Site):Prop:=
  v∉flippedArmFlag p critical r z ∧ v∉flippedArmFlag p critical (r/2) z ∧ v∉shiftedCrowdFlag p s t z

def terminalPair (U A B:Set Site):Prop:=∃a∈A,∃b∈B,Walk U a b

def hitsPiece (U:Set Site)(z:Site)(B:Set Site):Prop:=∃b∈sitePiece U z,b∈B

/-- All span-qualified pieces that reach a good counted old root cell have
the SAME physical owner, independently of how many such pieces were tested. -/
theorem clean_root_joins_every_large_piece {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{s t:ℕ}{r:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)(buf:cellBuffer frame z r)
    {G:Prop}(gate:(v∈siteArmFlag critical r z→G) ∧ (G→v∈siteArmFlag critical (r/2) z))
    (clean:cleanArmSite p r s t v z){x:Site}(large:pieceSpans (thresholdBoard frame p v) x (2*r)):
    z∈sitePiece (thresholdBoard frame p v) x ↔ G ∧ meetsAxialCell (thresholdBoard frame p v) x z s:=by
  have H:=two_sign_gate_assignment sp st room buf large gate
  constructor
  · intro inside
    by_contra miss
    exact clean.1 (H.1 ⟨inside,miss⟩)
  · intro seen
    by_contra miss
    rcases H.2 ⟨seen,miss⟩ with flip|two
    · exact clean.2.1 flip
    · exact clean.2.2 (crowd_to_shifted_labels two)

/-- For separated ordinary terminals, an open pair connection and old
critical weight at the root are precisely a true path from that root on
the good labels. There is no multipart matching or continuum surgery. -/
theorem clean_root_pair_iff {frame A B:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{s t:ℕ}{r:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)(buf:cellBuffer frame z r)
    {G:Prop}(gate:(v∈siteArmFlag critical r z→G) ∧ (G→v∈siteArmFlag critical (r/2) z))
    (clean:cleanArmSite p r s t v z)(self:z∈A)(tiny:A⊆boxAround z (s-1))
    (separate:∀a∈A,∀b∈B,2*r≤dist (equilateral a) (equilateral b)):
    (G ∧ terminalPair (thresholdBoard frame p v) A B) ↔ hitsPiece (thresholdBoard frame p v) z B:=by
  let U:=thresholdBoard frame p v
  constructor
  · rintro ⟨seen,a,aa,b,bb,path⟩
    have la:pieceSpans U a (2*r):=⟨a,Walk.refl path.1,b,path,separate a aa b bb⟩
    have join:Walk U a z:=(clean_root_joins_every_large_piece sp st room buf gate clean la).mpr
      ⟨seen,a,Walk.refl path.1,tiny aa⟩
    exact ⟨b,join.symm.trans path,bb⟩
  · rintro ⟨b,path,bb⟩
    have la:pieceSpans U z (2*r):=⟨z,Walk.refl path.1,b,path,separate z self b bb⟩
    exact ⟨((clean_root_joins_every_large_piece sp st room buf gate clean la).mp (Walk.refl path.1)).1,
      z,self,b,bb,path⟩

theorem bad_anchor_count (p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ)(v:ArmLabels)(I:Finset Site):
    ((I.filter (fun z=>¬cleanArmSite p r s t v z)).card:ℝ)≤occupationError I p r s t v:=by
  have E:((I.filter (fun z=>¬cleanArmSite p r s t v z)).card:ℝ)=∑z∈I,if ¬cleanArmSite p r s t v z then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter];simp
  rw [E]
  unfold occupationError flippedSiteCount crowdedSiteCount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  let Y:=fun E:Set ArmLabels=>E.indicator (fun _=>(1:ℝ)) v
  have nn (E:Set ArmLabels):0≤Y E:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  change (if ¬cleanArmSite p r s t v z then (1:ℝ) else 0)≤Y _+Y _+Y _
  have hit:(if ¬cleanArmSite p r s t v z then (1:ℝ) else 0)≤1:=by split <;> norm_num
  by_cases a:v∈flippedArmFlag p critical r z
  · rw [show Y (flippedArmFlag p critical r z)=1 from Set.indicator_of_mem a _]
    exact hit.trans (by linarith only [nn (flippedArmFlag p critical (r/2) z),nn (shiftedCrowdFlag p s t z)])
  by_cases b:v∈flippedArmFlag p critical (r/2) z
  · rw [show Y (flippedArmFlag p critical (r/2) z)=1 from Set.indicator_of_mem b _]
    exact hit.trans (by linarith only [nn (flippedArmFlag p critical r z),nn (shiftedCrowdFlag p s t z)])
  by_cases c:v∈shiftedCrowdFlag p s t z
  · rw [show Y (shiftedCrowdFlag p s t z)=1 from Set.indicator_of_mem c _]
    exact hit.trans (by linarith only [nn (flippedArmFlag p critical r z),nn (flippedArmFlag p critical (r/2) z)])
  rw [ite_eq_right (not_not_intro (show cleanArmSite p r s t v z from ⟨a,b,c⟩))]
  exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)

#print axioms clean_root_pair_iff
#print axioms bad_anchor_count
end KiwiLean.R404.Triangular.RecordCross
end
