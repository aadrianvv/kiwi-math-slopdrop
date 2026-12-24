import KiwiLean.R404.Dec23AccessibleInteriorChart
import KiwiLean.R404.ShortcutFixedQuad

/-! Strengthening the original fixed-quad lemma: a chart on a subarc with
accessible ends suffices. The input need not straighten the full original
arc or either original endpoint. Its strip passage and margin estimates are
those of ShortcutFixedQuad, applied between two interior parameter values. -/
noncomputable section
open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction
namespace KiwiLean.R404
private theorem eventually_uniform_slice_chart
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X] {F : ℕ → ShortcutTime →ᵇ X}
    {g : ShortcutTime →ᵇ X} (hLim : Tendsto F atTop (𝓝 g)) {B : ℝ} (hB : ∀ t, ‖g t‖ ≤ B)
    (h : X ≃ₜ ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, dist (h (F n t)) (h (g t)) < ε := by
  let K := closedBall (0 : X) (B+1)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hC := hc.uniformContinuousOn_of_continuous h.continuous.continuousOn
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.mp hC ε hε
  filter_upwards [Metric.tendsto_nhds.1 hLim d hd,Metric.tendsto_nhds.1 hLim 1 zero_lt_one] with n hn hn' t
  have H := BoundedContinuousFunction.dist_coe_le_dist (f := F n) (g := g) t
  have hg : g t ∈ K := by
    change dist (g t) 0 ≤ B+1
    rw [dist_zero_right]
    linarith only [hB t]
  have hF : F n t ∈ K := by
    change dist (F n t) 0 ≤ B+1
    have H' := dist_triangle (F n t) (g t) 0
    rw [dist_zero_right (g t)] at H'
    linarith only [H,H',hn',hB t]
  exact hD (F n t) hF (g t) hg (H.trans_lt hn)

theorem exists_fixed_quad_from_interior_chart
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [NormedSpace ℝ X]
    (charts : GPSArc.InteriorArcCharts X) {F : ℕ → ShortcutTime →ᵇ X} {g : ShortcutTime →ᵇ X}
    (hLim : Tendsto F atTop (𝓝 g)) {B γ : ℝ} (hB : ∀ t, ‖g t‖ ≤ B)
    (G : ShortcutTrimmedArc g γ) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hGU : G.arc 0 ∈ U) (hGV : G.arc 1 ∈ V) :
    ∃ Q : ShortcutQuad X, Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V ∧
      ∀ᶠ n in atTop, ∃ s t : ShortcutTime, Q.crossingOn (F n) s t ∧
        ∀ u ∈ Icc s t, |(Q.chart (F n u)).2| < Q.halfWidth := by
  obtain ⟨ta,tb,ab,inA,inB,h,hA,hB',Y⟩:=charts G.arc G.injective U V hU hV hGU hGV
  obtain ⟨sA,sa⟩:=G.surjective ta
  obtain ⟨sB,sb⟩:=G.surjective tb
  have st:(sA:ShortcutTime)<sB:=by
    by_contra! bad
    have H:=G.nondecreasing (show sB≤sA from bad)
    rw [sa,sb] at H
    exact ab.not_ge H
  let U' := h.symm ⁻¹' U
  let V' := h.symm ⁻¹' V
  have hU₀ : ((0,0) : ℝ × ℝ) ∈ U' := by
    change h.symm (0,0) ∈ U
    rw [← hA,h.symm_apply_apply]
    exact inA
  have hV₁ : ((1,0) : ℝ × ℝ) ∈ V' := by
    change h.symm (1,0) ∈ V
    rw [← hB',h.symm_apply_apply]
    exact inB
  obtain ⟨a,ha,hU'⟩ := Metric.isOpen_iff.1 (hU.preimage h.symm.continuous) _ hU₀
  obtain ⟨b,hb,hV'⟩ := Metric.isOpen_iff.1 (hV.preimage h.symm.continuous) _ hV₁
  let r := min (a/2) (min (b/2) (1/8))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hrA : r ≤ a/2 := min_le_left _ _
  have hrB : r ≤ b/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₈ : r ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  let Q : ShortcutQuad X := ⟨h,r,1-r,r,by linarith only [hr₈],hr⟩
  have hMargin₀ : Q.firstSide ⊆ U := by
    intro x hx
    have H : h x ∈ ball (0,0) a := by
      change max (dist (h x).1 0) (dist (h x).2 0) < a
      rcases hx with ⟨h₁,h₂⟩
      change (h x).1 = r at h₁
      change |(h x).2| ≤ r at h₂
      rw [h₁,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hr]
      exact max_lt (by linarith only [hrA,ha]) (by linarith only [h₂,hrA,ha])
    have H' := hU' H
    change h.symm (h x) ∈ U at H'
    rwa [h.symm_apply_apply] at H'
  have hMargin₁ : Q.lastSide ⊆ V := by
    intro x hx
    have H : h x ∈ ball (1,0) b := by
      change max (dist (h x).1 1) (dist (h x).2 0) < b
      rcases hx with ⟨h₁,h₂⟩
      change (h x).1 = 1-r at h₁
      change |(h x).2| ≤ r at h₂
      rw [h₁,Real.dist_eq,Real.dist_eq,sub_zero,show 1-r-1 = -r by ring,abs_neg,abs_of_pos hr]
      exact max_lt (by linarith only [hrB,hb]) (by linarith only [h₂,hrB,hb])
    have H' := hV' H
    change h.symm (h x) ∈ V at H'
    rwa [h.symm_apply_apply] at H'
  have hStart : h (g sA.val) = (0,0) :=by rw [←G.factor sA,sa,hA]
  have hEnd : h (g sB.val) = (1,0) :=by rw [←G.factor sB,sb,hB']
  have hY (t:ShortcutTime) (ht:t∈Icc sA.val sB.val):(h (g t)).2=0:=by
    let T:Icc G.start G.stop:=⟨t,sA.2.1.trans ht.1,ht.2.trans sB.2.2⟩
    rw [←G.factor T]
    exact Y _ ⟨sa ▸ G.nondecreasing (show sA≤T from ht.1),sb ▸ G.nondecreasing (show T≤sB from ht.2)⟩
  refine ⟨Q,hMargin₀,hMargin₁,?_⟩
  filter_upwards [eventually_uniform_slice_chart hLim hB h (half_pos hr)] with n hn
  let f (t : ShortcutTime) := (h (F n t)).1
  have hf : Continuous f := continuous_fst.comp (h.continuous.comp (F n).continuous)
  have hs : f sA.val < r := by
    have H := hn sA.val
    rw [hStart] at H
    change max (dist (f sA.val) 0) _ < r/2 at H
    have K := (le_max_left _ _).trans_lt H
    rw [Real.dist_eq,sub_zero] at K
    linarith only [le_abs_self (f sA.val),K,hr]
  have ht : 1-r < f sB.val := by
    have H := hn sB.val
    rw [hEnd] at H
    change max (dist (f sB.val) 1) _ < r/2 at H
    have K := (le_max_left _ _).trans_lt H
    rw [Real.dist_eq] at K
    linarith only [neg_le_abs (f sB.val-1),K,hr]
  have hNear (t : ShortcutTime) (ht : t ∈ Icc sA.val sB.val) : |(h (F n t)).2| < r := by
    have H := hn t
    change max (dist (h (F n t)).1 (h (g t)).1) (dist (h (F n t)).2 (h (g t)).2) < r/2 at H
    have H' := (le_max_right _ _).trans_lt H
    rw [hY t ht,Real.dist_eq,sub_zero] at H'
    linarith only [H',hr]
  obtain ⟨s,t,hs',hst,ht',hLeft,hRight,hBetween⟩ := exists_strip_passage f hf st.le Q.left_lt_right hs ht
  have hVertical (u : ShortcutTime) (hu : u ∈ Icc s t) : |(Q.chart (F n u)).2| < Q.halfWidth :=
    hNear u ⟨hs'.trans hu.1,hu.2.trans ht'⟩
  exact ⟨s,t,⟨hst,⟨hLeft,(hVertical _ ⟨le_rfl,hst.le⟩).le⟩,
    ⟨hRight,(hVertical _ ⟨hst.le,le_rfl⟩).le⟩,fun u hu => ⟨(hBetween u hu).1,(hBetween u hu).2,
      (hVertical u hu).le⟩⟩,hVertical⟩

#print axioms exists_fixed_quad_from_interior_chart

end KiwiLean.R404

end
