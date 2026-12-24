import KiwiLean.R404.Dec24SchoenfliesCrosscutRegions
import Mathlib.Topology.MetricSpace.Thickening

/-! Opposite sides of the actual closed infinite band cannot communicate
without crossing the lattice crosscut. Clip a putative path vertically,
then uniformly shrink its horizontal coordinate by a distance smaller
than the compact path's distance from the closed trace. The resulting
path in the open band avoids the upper Jordan return arc as well. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Metric Schoenflies
open scoped Classical
variable {s : ℕ} (r : RectangleCrossing s)

def bandClip (p : Plane) : Plane := (p.1,max (-(7*(s:ℝ)/2)) (min (7*(s:ℝ)/2) p.2))

theorem continuous_bandClip : Continuous (bandClip (s:=s)) := by unfold bandClip; fun_prop

theorem bandClip_bounds (p : Plane) : -(7*(s:ℝ)/2) ≤ (bandClip (s:=s) p).2 ∧
    (bandClip (s:=s) p).2 ≤ 7*(s:ℝ)/2 := by
  refine ⟨le_max_left _ _,max_le ?_ (min_le_left _ _)⟩
  have hs0 : (0:ℝ)≤ s := Nat.cast_nonneg s
  linarith

theorem bandClip_avoids (hs : 0 < s) {p : Plane} (hp : p∈RectangleCrossing.exteriorBand s ∩ r.traceᶜ) :
    bandClip (s:=s) p ∈ RectangleCrossing.exteriorBand s ∩ r.traceᶜ := by
  refine ⟨hp.1,?_⟩
  intro hit
  have hS : (0:ℝ)<s := by exact_mod_cast hs
  have hb := r.trace_vertical_bounds hit
  by_cases lo : p.2 < -(7*(s:ℝ)/2)
  · have E : (bandClip (s:=s) p).2 = -(7*(s:ℝ)/2) := by
      change max (-(7*(s:ℝ)/2)) (min (7*(s:ℝ)/2) p.2) = _
      exact max_eq_left ((min_le_right _ _).trans lo.le)
    rw [E] at hb; linarith [hb.1]
  by_cases hi : 7*(s:ℝ)/2 < p.2
  · have E : (bandClip (s:=s) p).2 = 7*(s:ℝ)/2 := by
      change max (-(7*(s:ℝ)/2)) (min (7*(s:ℝ)/2) p.2) = _
      rw [min_eq_left hi.le,max_eq_right (by linarith)]
    rw [E] at hb; linarith [hb.2]
  have E : bandClip (s:=s) p = p := by
    refine Prod.ext ?_ ?_
    · rfl
    · change max (-(7*(s:ℝ)/2)) (min (7*(s:ℝ)/2) p.2) = p.2
      rw [min_eq_right (le_of_not_gt hi),max_eq_right (le_of_not_gt lo)]
  exact hp.2 (E ▸ hit)

def bandShrink (τ : ℝ) (p : Plane) : Plane := ((1-τ)*p.1+τ*(3*(s:ℝ)/2),p.2)

theorem continuous_bandShrink (τ : ℝ) : Continuous (bandShrink (s:=s) τ) := by unfold bandShrink; fun_prop

theorem bandShrink_interior (hs : 0<s) {τ : ℝ} (hτ : 0<τ) (hτ1 : τ≤1) {p : Plane}
    (hp : p∈RectangleCrossing.exteriorBand s) : (s:ℝ)<(bandShrink (s:=s) τ p).1 ∧
    (bandShrink (s:=s) τ p).1<2*s := by
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hL : (s:ℝ)≤p.1 := hp.1
  have hR : p.1≤2*(s:ℝ) := hp.2
  change (s:ℝ)<(1-τ)*p.1+τ*(3*(s:ℝ)/2) ∧ (1-τ)*p.1+τ*(3*(s:ℝ)/2)<2*s
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr hL),
    mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr hR),mul_pos hτ hsR]

theorem bandShrink_distance {τ δ : ℝ} (hτ : 0≤τ) (hδ : τ*((s:ℝ)+1)≤δ) {p : Plane}
    (hp : p∈RectangleCrossing.exteriorBand s) : dist (bandShrink (s:=s) τ p) p ≤ δ := by
  have hsR : (0:ℝ)≤ s := Nat.cast_nonneg s
  have hL : (s:ℝ)≤p.1 := hp.1
  have hR : p.1≤2*(s:ℝ) := hp.2
  change max (dist ((1-τ)*p.1+τ*(3*(s:ℝ)/2)) p.1) (dist p.2 p.2) ≤ δ
  rw [dist_self,max_eq_left (dist_nonneg),Real.dist_eq,
    show (1-τ)*p.1+τ*(3*(s:ℝ)/2)-p.1=τ*(3*(s:ℝ)/2-p.1) by ring,abs_mul,abs_of_nonneg hτ]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hτ).trans hδ

theorem upper_lower_disjoint_native (hs : 0<s) : Disjoint r.upperPlane r.lowerPlane := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,ja⟩ := hx
  obtain ⟨b,hb,jb⟩ := hy
  have j := ja.symm.trans jb
  let P := j.somePath
  let K := Set.range (fun t => bandClip (s:=s) (P t))
  have hK : IsCompact K := isCompact_range ((continuous_bandClip (s:=s)).comp P.continuous)
  have hKsub : K⊆r.traceᶜ := by
    rintro z ⟨t,rfl⟩
    exact (bandClip_avoids r hs (j.somePath_mem t)).2
  obtain ⟨δ,hδ,hδK⟩ := hK.exists_cthickening_subset_open r.isClosed_trace.isOpen_compl hKsub
  let τ : ℝ := min (1/2) (δ/((s:ℝ)+1))
  have hτ : 0<τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ≤1 := (min_le_left _ _).trans (by norm_num)
  have hτδ : τ*((s:ℝ)+1)≤δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ψ := fun p : Plane => chart.symm (bandShrink (s:=s) τ (bandClip (s:=s) p))
  have hψ : Continuous ψ := chart.symm.continuous.comp ((continuous_bandShrink (s:=s) τ).comp (continuous_bandClip (s:=s)))
  have hS : (0:ℝ)<s := by exact_mod_cast hs
  have bounds (t : unitInterval) : (s:ℝ)<(ψ (P t)) 0 ∧ (ψ (P t)) 0<2*s ∧
      -(7*(s:ℝ)/2)≤(ψ (P t)) 1 ∧ (ψ (P t)) 1≤7*(s:ℝ)/2 := by
    have B := (bandClip_avoids r hs (j.somePath_mem t)).1
    have H := bandShrink_interior hs hτ hτ1 B
    have V := bandClip_bounds (s:=s) (P t)
    simpa [ψ,bandShrink] using And.intro H.1 (And.intro H.2 V)
  have offTrace (t : unitInterval) : ψ (P t) ∉ nativeTrace r := by
    let q := bandClip (s:=s) (P t)
    let p := bandShrink (s:=s) τ q
    have hq : q∈K := ⟨t,rfl⟩
    have hb := (bandClip_avoids r hs (j.somePath_mem t)).1
    have hdist : dist p q≤δ := bandShrink_distance hτ.le hτδ hb
    have hp : p∉r.trace := hδK (mem_cthickening_of_dist_le p q δ K hq hdist)
    intro hm
    obtain ⟨z,hz,eq⟩ := hm
    have E : z=p := chart.symm.injective eq
    exact hp (E ▸ hz)
  have off (t : unitInterval) : ψ (P t) ∉ topCurve r := by
    intro hm
    rcases hm with hm|hm
    · exact offTrace t hm
    · have B := bounds t
      rcases GPSArc.mem_capArc.mp hm with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
      · linarith [B.1]
      · linarith [B.2.2.2]
      · linarith [B.2.1]
  have hpa : P 0 = a := P.source
  have hpb : P 1 = b := P.target
  have atop : ψ a ∈ topStrip (s:=s) := by
    have B := bounds 0
    rw [hpa] at B
    refine ⟨B.1,B.2.1,?_,by linarith [B.2.2.2]⟩
    change 3*(s:ℝ)<chart.symm (bandShrink (s:=s) τ (bandClip (s:=s) a)) 1
    rw [chart_symm_one]
    change 3*(s:ℝ)<(bandClip (s:=s) a).2
    change 3*(s:ℝ)<max (-(7*(s:ℝ)/2)) (min (7*(s:ℝ)/2) a.2)
    exact (lt_min (by linarith) ha).trans_le (le_max_right _ _)
  have bbelow : (ψ b) 1 < -(3*(s:ℝ)) := by
    change chart.symm (bandShrink (s:=s) τ (bandClip (s:=s) b)) 1 < -(3*(s:ℝ))
    rw [chart_symm_one]
    change max (-(7*(s:ℝ)/2)) (min (7*(s:ℝ)/2) b.2) < -(3*(s:ℝ))
    exact max_lt (by linarith) ((min_le_right _ _).trans_lt hb)
  let Q := Set.range (fun t => ψ (P t))
  have conQ : IsConnected Q := isConnected_range (hψ.comp P.continuous)
  have aQ : ψ a ∈ Q := ⟨0,congrArg ψ hpa⟩
  have bQ : ψ b ∈ Q := ⟨1,congrArg ψ hpb⟩
  have outside : Q ⊆ (topCurve r)ᶜ := by rintro z ⟨t,rfl⟩; exact off t
  have insideA := topStrip_subset_inside r hs atop
  have hcomp := conQ.isPreconnected.subset_connectedComponentIn aQ outside
  have insideB := connectedComponentIn_subset_inside insideA (hcomp bQ)
  have Y := GPSArc.inside_coord_bounds 1 (fun _ hz => cappedCurve_bounds_top r hs hz) insideB
  exact (not_lt_of_ge Y.1) bbelow

theorem crosscutTwoSides_native (hs : 0<s) : RectangleCrossing.CrosscutTwoSides s := by
  intro r
  exact ⟨(native_trace_both_side_closures r hs).1,(native_trace_both_side_closures r hs).2,
    upper_lower_disjoint_native r hs⟩

#print axioms crosscutTwoSides_native
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
