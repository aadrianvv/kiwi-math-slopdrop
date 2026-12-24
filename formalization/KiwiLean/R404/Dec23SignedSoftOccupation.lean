import KiwiLean.R404.Dec23FixedCellArmGate
import KiwiLean.R404.Dec23SignedComponentCount
import KiwiLean.R404.Dec23SoftHausdorffArea
import KiwiLean.R404.Dec23CamiaCountingMeasure

/-! The continuous proxy is the ordinary combined critical component counting measure applied to the Hausdorff collar of the new component, not a smoothed nearcritical mass hypothesis. The error is paid by exactly the same three actual Bernoulli counts as for a hard cell. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory TopologicalSpace KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Classical

def occupiedOldSites (W:Finset Site)(frame:Set Site)(v:ArmLabels)(r:ℝ):Finset Site:=
  W.filter (fun z=>pieceSpans (thresholdBoard frame critical v) z r)

/-- Given the literal occupied vertex list of the new component, the positive support of the continuous test is contained in the original comparison cell. -/
theorem finite_nearCollar_hits {R e:ℝ}(rp:0<R)(ep:0<e){C:Finset Site}(c:C.Nonempty){z:Site}{s:ℕ}
    (buffer:2*e*R≤((s-1:ℕ):ℝ))
    (seen:0<UnmarkedArea.nearCollar ep (areaFiniteSupport R C c) (areaPoint R z)):
    ∃y∈C,y∈boxAround z (s-1):=by
  let S:=areaFiniteSupport R C c
  have H:infDist (areaPoint R z) (S:Set (ℝ×ℝ))<2*e:=lt_of_not_ge fun far=>seen.ne' (UnmarkedArea.nearCollar_zero ep far)
  obtain ⟨_,⟨y,cy,rfl⟩,d⟩:=(infDist_lt_iff S.nonempty).mp H
  rw [areaPoint_dist rp] at d
  change ∃y∈C,latticeDist z y≤s-1
  exact ⟨y,cy,by exact_mod_cast ((div_lt_iff₀ rp).mp d).le.trans buffer⟩

theorem finite_nearCollar_full {R e:ℝ}(ep:0<e){C:Finset Site}(c:C.Nonempty){z:Site}(mem:z∈C):
    UnmarkedArea.nearCollar ep (areaFiniteSupport R C c) (areaPoint R z)=1:=by
  apply UnmarkedArea.nearCollar_full ep (y:=areaPoint R z)
  · exact ⟨z,mem,rfl⟩
  · simpa only [dist_self] using ep.le

/-- Absolute error for *any* possibly label-dependent finite component, simultaneously. The old measure contains only critical sites in clusters of diameter ≥r and the cutoff never inspects the areas of new components. -/
theorem signed_gate_soft_occupation (W:Finset Site)(frame:Set Site)(p:Icc (0:ℝ) 1)(v:ArmLabels)(x:Site)
    {s t:ℕ}{r R e:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(large:pieceSpans (thresholdBoard frame p v) x (2*r))
    (C:Finset Site)(c:C.Nonempty)(exactC:(C:Set Site)=sitePiece (thresholdBoard frame p v) x)
    (G:Site→Prop)(gate:∀z∈W,(v∈siteArmFlag critical r z→G z) ∧ (G z→v∈siteArmFlag critical (r/2) z))
    (rp:0<R)(ep:0<e)(buffer:2*e*R≤((s-1:ℕ):ℝ)):
    |((W.filter (fun z=>z∈C)).card:ℝ)-
      ((areaClusterMeasure R 1 (W.filter G)).testAgainstNN
        (UnmarkedArea.nearCollar ep (areaFiniteSupport R C c)):ℝ)|≤
      flippedSiteCount W p critical r v+flippedSiteCount W p critical (r/2) v+crowdedSiteCount W p s t v:=by
  let A:=fun z:Site=>z∈C
  let O:=G
  let B:=fun z:Site=>G z∧meetsAxialCell (thresholdBoard frame p v) x z s
  let u:=fun z:Site=>(UnmarkedArea.nearCollar ep (areaFiniteSupport R C c) (areaPoint R z):ℝ)
  let Y:=fun z:Site=>if O z then u z else 0
  let J:=fun S:Set ArmLabels=>S.indicator (fun _=>(1:ℝ)) v
  have nn (S:Set ArmLabels):0≤J S:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  have site (z:Site) (w:z∈W):
      |(if A z then (1:ℝ) else 0)-Y z|≤J (flippedArmFlag p critical r z)+J (flippedArmFlag p critical (r/2) z)+J (shiftedCrowdFlag p s t z):=by
    let P:=J (flippedArmFlag p critical r z)
    let Q:=J (flippedArmFlag p critical (r/2) z)
    let S:=J (shiftedCrowdFlag p s t z)
    change _≤P+Q+S
    have non:0≤P+Q+S:=add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
    have both:=two_sign_gate_assignment (z:=z) sp st room (buf z w) large (gate z w)
    have U:0≤u z:=NNReal.coe_nonneg _
    have V:u z≤1:=by exact_mod_cast UnmarkedArea.nearCollar_le_one ep (areaFiniteSupport R C c) (areaPoint R z)
    by_cases mem:A z
    · have h:z∈sitePiece (thresholdBoard frame p v) x:=exactC ▸ (show z∈(C:Set Site) from mem)
      have uf:u z=1:=by exact_mod_cast finite_nearCollar_full ep c mem
      rw [if_pos mem]
      by_cases good:O z
      · simp only [Y,if_pos good,uf,sub_self,abs_zero];exact non
      · have mb:¬B z:=fun v=>good v.1
        have one:P=1:=Set.indicator_of_mem (both.1 ⟨h,mb⟩) _
        simp only [Y,if_neg good,sub_zero,abs_one,one]
        linarith only [nn (flippedArmFlag p critical (r/2) z),nn (shiftedCrowdFlag p s t z)]
    · have h:z∉sitePiece (thresholdBoard frame p v) x:=fun hz=>mem (show z∈C from exactC.symm ▸ hz)
      rw [if_neg mem,zero_sub,abs_neg]
      by_cases good:O z
      · rw [show Y z=u z from if_pos good,abs_of_nonneg U]
        by_cases zero:u z=0
        · rwa [zero]
        have yes:0<UnmarkedArea.nearCollar ep (areaFiniteSupport R C c) (areaPoint R z):=by exact_mod_cast lt_of_le_of_ne U (Ne.symm zero)
        obtain ⟨y,cy,near⟩:=finite_nearCollar_hits rp ep c buffer yes
        have bv:B z:=⟨good,y,exactC ▸ (show y∈(C:Set Site) from cy),near⟩
        rcases both.2 ⟨bv,h⟩ with bad|bad
        · have one:Q=1:=Set.indicator_of_mem bad _
          linarith only [one,V,nn (flippedArmFlag p critical r z),nn (shiftedCrowdFlag p s t z)]
        · have one:S=1:=Set.indicator_of_mem (crowd_to_shifted_labels bad) _
          linarith only [one,V,nn (flippedArmFlag p critical r z),nn (flippedArmFlag p critical (r/2) z)]
      · simpa only [Y,if_neg good,abs_zero] using non
  have count:((W.filter (fun z=>z∈C)).card:ℝ)=∑z∈W,if A z then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter];simp [A]
  have area:((areaClusterMeasure R 1 (W.filter G)).testAgainstNN
      (UnmarkedArea.nearCollar ep (areaFiniteSupport R C c)):ℝ)=∑z∈W,Y z:=by
    rw [areaClusterMeasure_eval,one_mul,NNReal.coe_sum]
    simp only [Finset.sum_filter,Y,O,u]
  rw [count,area,←Finset.sum_sub_distrib]
  unfold flippedSiteCount crowdedSiteCount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum site)

theorem signed_soft_occupation_sandwich (W:Finset Site)(frame:Set Site)(p:Icc (0:ℝ) 1)(v:ArmLabels)(x:Site)
    {s t:ℕ}{r R e:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(large:pieceSpans (thresholdBoard frame p v) x (2*r))
    (C:Finset Site)(c:C.Nonempty)(exactC:(C:Set Site)=sitePiece (thresholdBoard frame p v) x)
    (rp:0<R)(ep:0<e)(buffer:2*e*R≤((s-1:ℕ):ℝ)):
    |((W.filter (fun z=>z∈C)).card:ℝ)-
      ((areaClusterMeasure R 1 (occupiedOldSites W frame v r)).testAgainstNN
        (UnmarkedArea.nearCollar ep (areaFiniteSupport R C c)):ℝ)|≤
      flippedSiteCount W p critical r v+flippedSiteCount W p critical (r/2) v+crowdedSiteCount W p s t v:=by
  apply signed_gate_soft_occupation W frame p v x sp st room buf large C c exactC (fun z=>pieceSpans (thresholdBoard frame critical v) z r) _ rp ep buffer
  intro z wz
  have pos:0<r:=lt_of_le_of_lt (by positivity:0≤4*(t:ℝ)) room
  constructor
  · intro flag
    obtain ⟨y,P,dist⟩:=flag_has_frame_path pos (buf z wz) flag
    exact ⟨z,Walk.refl P.1,y,P,dist⟩
  · intro h
    exact flag_of_spanning_piece (by rwa [show 2*(r/2)=r by ring])

#print axioms signed_gate_soft_occupation
#print axioms finite_nearCollar_hits
#print axioms signed_soft_occupation_sandwich
end KiwiLean.R404.Triangular.RecordCross
end
