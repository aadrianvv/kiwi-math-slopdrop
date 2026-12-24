import KiwiLean.R404.Dec23SignedAreaSelector
import KiwiLean.R404.Dec23CubicMeshCrowding
/-! Simultaneous all-site price, including random fragment selection. The new state is observed only through the e-neighborhood of a chosen unweighted component. The mass in it is computed from actual critical components of diameter b or larger. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def shiftedCrowdFlag (p:Icc (0:ℝ) 1) (s t:ℕ) (z:Site):Set ArmLabels:=
  (shiftConfig z ∘ shortcutThresholdConfig p) ⁻¹' (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t)

theorem twin_annulus_to_origin {ω:Config} {z:Site} {s t:ℕ} (H:ω∈twinOpenAnnulus z s t):
    shiftConfig z ω∈twinOpenAnnulus 0 s t:=by
  obtain ⟨U,V,dis,u,v⟩:=H
  let f:=fun x:Site=>-z+x
  have d (x:Site):latticeDist 0 (f x)=latticeDist z x:=by simpa only [neg_add_cancel,f] using latticeDist_add_left (-z) z x
  have shift {W:Set Site} (w:annWitness ω z s t W):annWitness (shiftConfig z ω) 0 s t (f '' W):=by
    obtain ⟨good,a,b,aa,bb,P⟩:=w
    refine ⟨?_,f a,f b,(d a).trans aa,(d b).trans bb,?_⟩
    · rintro _ ⟨x,ww,rfl⟩
      obtain ⟨op,out,inside⟩:=good ww
      refine ⟨?_,?_,?_⟩
      · change ω (z+(-z+x))=true
        simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω x=true from op)
      · change latticeDist 0 (f x)≤t
        rwa [d]
      · change ¬latticeDist 0 (f x)≤s-1
        rwa [d]
    · exact P.add_left (-z) (fun x hx=>⟨x,hx,rfl⟩)
  have dis':Disjoint (f '' U) (f '' V):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,A,rfl⟩ ⟨b,B,eq⟩
    have ba:b=a:=add_left_cancel eq
    exact Set.disjoint_left.mp dis A (ba ▸ B)
  exact ⟨_,_,dis',shift u,shift v⟩

theorem crowd_to_shifted_labels {v:ArmLabels} {p:Icc (0:ℝ) 1} {s t:ℕ}{z:Site}
    (H:shortcutThresholdConfig p v∈fullPlaneArm z (s-1)∩twinOpenAnnulus z s t):
    v∈shiftedCrowdFlag p s t z:=by
  refine ⟨?_,twin_annulus_to_origin H.2⟩
  have h:=H.1
  rwa [fullPlaneArm_eq_preimage_shift] at h

theorem meas_crowd_origin (s t:ℕ):MeasurableSet (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t):=
  ((reads_fullPlaneArm 0 _).asColors.measurableSet (finite_boxAround 0 _)).inter
    ((twin_annulus_reads 0 s t).asColors.measurableSet ((finite_boxAround 0 t).subset inter_subset_left))

theorem shiftedCrowdFlag_meas (p:Icc (0:ℝ) 1) (s t:ℕ) (z:Site):MeasurableSet (shiftedCrowdFlag p s t z):=
  ((meas_crowd_origin s t).preimage (measurePreserving_shiftConfig p z).measurable).preimage
    (measurePreserving_shortcutThresholdConfig p).measurable

def crowdedSiteCount (W:Finset Site) (p:Icc (0:ℝ) 1) (s t:ℕ) (v:ArmLabels):ℝ:=
  ∑ z∈W,(shiftedCrowdFlag p s t z).indicator (fun _=>(1:ℝ)) v

theorem exact_crowded_area (W:Finset Site) (p:Icc (0:ℝ) 1) (s t:ℕ):
    (∫v,crowdedSiteCount W p s t v ∂shortcutUniformProduct)=
      (W.card:ℝ)*(siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t):=by
  have E (z:Site): (∫v,(shiftedCrowdFlag p s t z).indicator (fun _=>(1:ℝ)) v ∂shortcutUniformProduct)=
      (siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t):=
    (integral_indicator_one (shiftedCrowdFlag_meas p s t z)).trans
      (((measurePreserving_shiftConfig p z).comp (measurePreserving_shortcutThresholdConfig p)).measureReal_preimage (meas_crowd_origin s t).nullMeasurableSet)
  unfold crowdedSiteCount
  rw [integral_finsetSum W (fun z _=>(integrable_const 1).indicator (shiftedCrowdFlag_meas p s t z))]
  simp_rw [E]
  simp

/-- Uniform in the chosen frame and macroscopic component; the three error counts on the right do not depend on either random choice. This simultaneously prices the total area assigned to any selected piece or fragment. -/
theorem signed_component_count_sandwich (W:Finset Site) (frame:Set Site)(p:Icc (0:ℝ) 1)(v:ArmLabels)(x:Site)
    {s t:ℕ}{r:ℝ}(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀z∈W,cellBuffer frame z r)(large:pieceSpans (thresholdBoard frame p v) x (2*r)):
    |((W.filter (fun z=>z∈sitePiece (thresholdBoard frame p v) x)).card:ℝ)-
      ((W.filter (fun z=>oldAreaSelector frame p v x z r s)).card:ℝ)|≤
      flippedSiteCount W p critical r v+flippedSiteCount W p critical (r/2) v+crowdedSiteCount W p s t v:=by
  let A:=sitePiece (thresholdBoard frame p v) x
  let B:=fun z=>oldAreaSelector frame p v x z r s
  have count (S:Site→Prop) [DecidablePred S]:((W.filter S).card:ℝ)=∑ z∈W,if S z then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter];simp
  rw [count,count,←Finset.sum_sub_distrib]
  unfold flippedSiteCount crowdedSiteCount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z wz=>?_ )
  have both:=signed_sector_area_sandwich (z:=z) sp st room (buf z wz) large
  let I:=fun E:Set ArmLabels=>E.indicator (fun _=>(1:ℝ)) v
  have nn (E:Set ArmLabels):0≤I E:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  change |(if z∈A then (1:ℝ) else 0)-(if B z then 1 else 0)|≤I (flippedArmFlag p critical r z)+I (flippedArmFlag p critical (r/2) z)+I (shiftedCrowdFlag p s t z)
  by_cases a:z∈A <;> by_cases b:B z
  · simp only [a,b,ite_true,sub_self,abs_zero];exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
  · have one:I (flippedArmFlag p critical r z)=1:=Set.indicator_of_mem (both.1 ⟨a,b⟩) _
    simp only [a,b,ite_true,ite_false,sub_zero,abs_one,one]
    linarith only [nn (flippedArmFlag p critical (r/2) z),nn (shiftedCrowdFlag p s t z)]
  · have bad:=both.2 ⟨b,a⟩
    simp only [a,b,ite_true,ite_false,zero_sub,abs_neg,abs_one]
    rcases bad with bad|bad
    · have one:I (flippedArmFlag p critical (r/2) z)=1:=Set.indicator_of_mem bad _
      linarith only [one,nn (flippedArmFlag p critical r z),nn (shiftedCrowdFlag p s t z)]
    · have one:I (shiftedCrowdFlag p s t z)=1:=Set.indicator_of_mem (crowd_to_shifted_labels bad) _
      linarith only [one,nn (flippedArmFlag p critical r z),nn (flippedArmFlag p critical (r/2) z)]
  · simp only [a,b,ite_false,sub_self,abs_zero];exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)

#print axioms exact_crowded_area
#print axioms signed_component_count_sandwich
end KiwiLean.R404.Triangular.RecordCross
end
