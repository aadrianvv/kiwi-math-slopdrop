import KiwiLean.R404.Dec24SchoenfliesCrosscutCaps

/-! Native capped Jordan regions supply actual upper/lower connections
and closure of both sides along the entire original crosscut. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Metric Schoenflies
open scoped Classical
variable {s : ℕ} (r : RectangleCrossing s)

def topCurve : Set DPlane := cappedCurve r (4*(s:ℝ))
def bottomCurve : Set DPlane := cappedCurve r (-(4*(s:ℝ)))

theorem topSeparating (hs : 0 < s) : IsSeparating (topCurve r) :=
  cappedCurve_separating r hs (Or.inr (by
    have Hs : (0:ℝ)<s := by exact_mod_cast hs
    linarith))

theorem bottomSeparating (hs : 0 < s) : IsSeparating (bottomCurve r) :=
  cappedCurve_separating r hs (Or.inl (by
    have Hs : (0:ℝ)<s := by exact_mod_cast hs
    linarith))

theorem inside_capped_bounds_x (hs : 0 < s) {H : ℝ} {w : DPlane} (hw : w∈inside (cappedCurve r H)) :
    (s:ℝ) ≤ w 0 ∧ w 0 ≤ 2*s := GPSArc.inside_coord_bounds 0 (fun _ hz => cappedCurve_bounds_x r hs hz) hw

theorem inside_near_cap (hs : 0 < s) {H : ℝ} (hH : H< -(3*(s:ℝ)) ∨ 3*(s:ℝ)<H) :
    ∃ w ∈ inside (cappedCurve r H), (s:ℝ)<w 0 ∧ w 0<2*s ∧ |w 1-H| < (s:ℝ)/4 := by
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  let z := Schoenflies.Plane.mk (3*(s:ℝ)/2) H
  have hC : z∈cappedCurve r H := by
    apply Or.inr
    apply GPSArc.capArc_top_mem
    rw [segment_eq_Icc (by linarith : (s:ℝ)≤2*s)]
    exact ⟨by linarith,by linarith⟩
  have sep := cappedCurve_separating r hs hH
  have hz : z∈closure (inside (cappedCurve r H)) := frontier_subset_closure (by rw [sep.frontier_inside]; exact hC)
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.1 hz ((s:ℝ)/4) (by positivity)
  have hd' : dist w z < (s:ℝ)/4 := by simpa only [dist_comm w z] using hd
  have hdist : Schoenflies.Plane.supDist w z ≤ dist w z := by
    rw [dist_eq_norm]; exact Schoenflies.Plane.supNorm_le_norm _
  have h0 := (Schoenflies.Plane.abs_sub_zero_le_supDist w z).trans_lt (hdist.trans_lt hd')
  have h1 := (Schoenflies.Plane.abs_sub_one_le_supDist w z).trans_lt (hdist.trans_lt hd')
  change |w 0-3*(s:ℝ)/2| < (s:ℝ)/4 at h0
  change |w 1-H| < (s:ℝ)/4 at h1
  exact ⟨w,hw,by linarith [(abs_lt.mp h0).1],by linarith [(abs_lt.mp h0).2],h1⟩

theorem top_witness (hs : 0 < s) : ∃ w∈inside (topCurve r),
    (s:ℝ)<w 0 ∧ w 0<2*s ∧ 3*(s:ℝ)<w 1 ∧ w 1<4*s := by
  have hS : (0:ℝ)<s := by exact_mod_cast hs
  obtain ⟨w,hw,hL,hR,hy⟩ := inside_near_cap r hs (H:=4*(s:ℝ)) (Or.inr (by linarith))
  have hY := GPSArc.inside_coord_bounds 1 (fun _ h => cappedCurve_bounds_top r hs h) hw
  have neq : w 1 ≠ 4*(s:ℝ) := by
    intro eq
    apply inside_subset_compl hw
    apply Or.inr
    apply GPSArc.mem_capArc.mpr
    refine Or.inr (Or.inl ⟨eq,?_⟩)
    rw [segment_eq_Icc (by linarith : (s:ℝ)≤2*s)]
    exact ⟨hL.le,hR.le⟩
  exact ⟨w,hw,hL,hR,by linarith [(abs_lt.mp hy).1],lt_of_le_of_ne hY.2 neq⟩

theorem bottom_witness (hs : 0 < s) : ∃ w∈inside (bottomCurve r),
    (s:ℝ)<w 0 ∧ w 0<2*s ∧ -(4*(s:ℝ))<w 1 ∧ w 1< -(3*(s:ℝ)) := by
  have hS : (0:ℝ)<s := by exact_mod_cast hs
  obtain ⟨w,hw,hL,hR,hy⟩ := inside_near_cap r hs (H:= -(4*(s:ℝ))) (Or.inl (by linarith))
  have hY := GPSArc.inside_coord_bounds 1 (fun _ h => cappedCurve_bounds_bottom r hs h) hw
  have neq : w 1 ≠ -(4*(s:ℝ)) := by
    intro eq
    apply inside_subset_compl hw
    apply Or.inr
    apply GPSArc.mem_capArc.mpr
    refine Or.inr (Or.inl ⟨eq,?_⟩)
    rw [segment_eq_Icc (by linarith : (s:ℝ)≤2*s)]
    exact ⟨hL.le,hR.le⟩
  exact ⟨w,hw,hL,hR,lt_of_le_of_ne hY.1 neq.symm,by linarith [(abs_lt.mp hy).2]⟩

theorem image_inside_avoids_trace (hs : 0 < s) (H : ℝ) :
    chart '' inside (cappedCurve r H) ⊆ RectangleCrossing.exteriorBand s ∩ r.traceᶜ := by
  rintro p ⟨w,hw,rfl⟩
  have bounds := inside_capped_bounds_x r hs hw
  refine ⟨?_,?_⟩
  · change (s:ℝ)≤(chart w).1 ∧ (chart w).1≤2*s
    simpa using bounds
  · intro hm
    exact inside_subset_compl hw (Or.inl ⟨chart w,hm,chart.symm_apply_apply w⟩)

theorem image_inside_top_upper (hs : 0 < s) : chart '' inside (topCurve r) ⊆ r.upperPlane := by
  rintro p ⟨w,hw,rfl⟩
  obtain ⟨z,hz,_,_,hy,_⟩ := top_witness r hs
  have sep := topSeparating r hs
  have joined := (GPSArc.open_connected_pathConnected sep.isOpen_inside sep.isConnected_inside).joinedIn w hw z hz
  exact ⟨chart z,by simpa using hy,(joined.map chart.continuous.continuousOn).mono (image_inside_avoids_trace r hs _)⟩

theorem image_inside_bottom_lower (hs : 0 < s) : chart '' inside (bottomCurve r) ⊆ r.lowerPlane := by
  rintro p ⟨w,hw,rfl⟩
  obtain ⟨z,hz,_,_,_,hy⟩ := bottom_witness r hs
  have sep := bottomSeparating r hs
  have joined := (GPSArc.open_connected_pathConnected sep.isOpen_inside sep.isConnected_inside).joinedIn w hw z hz
  exact ⟨chart z,by simpa using hy,(joined.map chart.continuous.continuousOn).mono (image_inside_avoids_trace r hs _)⟩

theorem native_trace_both_side_closures (hs : 0 < s) : r.trace ⊆ closure r.upperPlane ∧ r.trace ⊆ closure r.lowerPlane := by
  constructor
  · intro x hx
    have H : chart.symm x∈frontier (inside (topCurve r)) := by rw [(topSeparating r hs).frontier_inside]; exact Or.inl ⟨x,hx,rfl⟩
    apply closure_mono (image_inside_top_upper r hs)
    rw [←chart.image_closure]
    exact ⟨chart.symm x,frontier_subset_closure H,chart.apply_symm_apply x⟩
  · intro x hx
    have H : chart.symm x∈frontier (inside (bottomCurve r)) := by rw [(bottomSeparating r hs).frontier_inside]; exact Or.inl ⟨x,hx,rfl⟩
    apply closure_mono (image_inside_bottom_lower r hs)
    rw [←chart.image_closure]
    exact ⟨chart.symm x,frontier_subset_closure H,chart.apply_symm_apply x⟩

def topStrip : Set DPlane := {p | (s:ℝ)<p 0 ∧ p 0<2*s ∧ 3*(s:ℝ)<p 1 ∧ p 1<4*s}

theorem topStrip_subset_inside (hs : 0 < s) : topStrip (s:=s) ⊆ inside (topCurve r) := by
  obtain ⟨w,hw,hL,hR,hy,hH⟩ := top_witness r hs
  have hwS : w∈topStrip (s:=s) := ⟨hL,hR,hy,hH⟩
  let U : Set Plane := Ioo (s:ℝ) (2*s) ×ˢ Ioo (3*(s:ℝ)) (4*s)
  have he : topStrip (s:=s) = chart.symm '' U := by
    ext p
    constructor
    · intro hp
      exact ⟨chart p,by simpa [U,topStrip,and_assoc] using hp,chart.symm_apply_apply p⟩
    · rintro ⟨q,hq,rfl⟩
      simpa [U,topStrip,and_assoc] using hq
  have pc : IsPathConnected (topStrip (s:=s)) := by
    rw [he]
    have hU : U.Nonempty := ⟨chart w,by simpa [U,topStrip,and_assoc] using hwS⟩
    have cv : Convex ℝ U := (convex_Ioo _ _).prod (convex_Ioo _ _)
    exact (cv.isPathConnected hU).image chart.symm.continuous
  have off : topStrip (s:=s) ⊆ (topCurve r)ᶜ := by
    intro p hp h
    rcases h with h|h
    · exact (not_lt_of_ge (nativeTrace_bounds r h).2.2.2) hp.2.2.1
    · rcases GPSArc.mem_capArc.mp h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
      · exact hp.1.ne' h
      · exact hp.2.2.2.ne h
      · exact hp.2.1.ne h
  have sub := (IsPathConnected.isConnected pc).isPreconnected.subset_connectedComponentIn hwS off
  exact sub.trans (connectedComponentIn_subset_inside hw)

#print axioms native_trace_both_side_closures
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
