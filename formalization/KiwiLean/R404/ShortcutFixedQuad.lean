import KiwiLean.R404.TriangularShortcutJordanArc
import KiwiLean.R404.ShortcutStripPassage

/-! R404 SHORTCUTS §4: straighten a trimmed arc with the explicit
classical planar arc-Schoenflies input. A fixed pulled-back rectangle
has both end sides strictly in the enlarged targets, and all late
polygonal approximants cross it with room from the lateral sides. -/

noncomputable section

open Set Filter Function Metric
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404

structure ShortcutQuad (X : Type*) [TopologicalSpace X] where
  chart : X ≃ₜ ℝ × ℝ
  left : ℝ
  right : ℝ
  halfWidth : ℝ
  left_lt_right : left < right
  width_pos : 0 < halfWidth

namespace ShortcutQuad

variable {X : Type*} [TopologicalSpace X]

def firstSide (Q : ShortcutQuad X) : Set X :=
  {z | (Q.chart z).1 = Q.left ∧ |(Q.chart z).2| ≤ Q.halfWidth}

def lastSide (Q : ShortcutQuad X) : Set X :=
  {z | (Q.chart z).1 = Q.right ∧ |(Q.chart z).2| ≤ Q.halfWidth}

def rectangle (Q : ShortcutQuad X) : Set X :=
  {z | Q.left ≤ (Q.chart z).1 ∧ (Q.chart z).1 ≤ Q.right ∧ |(Q.chart z).2| ≤ Q.halfWidth}

def crossingOn (Q : ShortcutQuad X) (f : ShortcutTime → X) (s t : ShortcutTime) : Prop :=
  s < t ∧ f s ∈ Q.firstSide ∧ f t ∈ Q.lastSide ∧ ∀ u ∈ Icc s t, f u ∈ Q.rectangle

def crossedBy (Q : ShortcutQuad X) (S : Set X) : Prop :=
  ∃ (f : ShortcutTime → X) (s t : ShortcutTime), Continuous f ∧ Q.crossingOn f s t ∧
    ∀ u ∈ Icc s t, f u ∈ S

end ShortcutQuad

/-- Only the classical planar arc straightening theorem is supplied
here. This is a geometric input, not a percolation crossing premise. -/
def ShortcutArcStraightening (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (g : C(unitInterval, X)), Injective g →
    ∃ h : X ≃ₜ ℝ × ℝ, ∀ t : unitInterval, h (g t) = (t.val,0)

private theorem eventually_uniform_chart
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

theorem exists_fixed_quad_crossed_by_late_approximants
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    (straighten : ShortcutArcStraightening X) {F : ℕ → ShortcutTime →ᵇ X} {g : ShortcutTime →ᵇ X}
    (hLim : Tendsto F atTop (𝓝 g)) {B γ : ℝ} (hB : ∀ t, ‖g t‖ ≤ B)
    (G : ShortcutTrimmedArc g γ) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hGU : G.arc 0 ∈ U) (hGV : G.arc 1 ∈ V) :
    ∃ Q : ShortcutQuad X, Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V ∧
      ∀ᶠ n in atTop, ∃ s t : ShortcutTime, Q.crossingOn (F n) s t ∧
        ∀ u ∈ Icc s t, |(Q.chart (F n u)).2| < Q.halfWidth := by
  obtain ⟨h,hh⟩ := straighten G.arc G.injective
  let U' := h.symm ⁻¹' U
  let V' := h.symm ⁻¹' V
  have hU₀ : ((0,0) : ℝ × ℝ) ∈ U' := by
    change h.symm (0,0) ∈ U
    rw [← show h (G.arc 0) = (0,0) from hh 0,h.symm_apply_apply]
    exact hGU
  have hV₁ : ((1,0) : ℝ × ℝ) ∈ V' := by
    change h.symm (1,0) ∈ V
    rw [← show h (G.arc 1) = (1,0) from hh 1,h.symm_apply_apply]
    exact hGV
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
  have hStart : h (g G.start) = (0,0) := by
    have H := G.factor ⟨G.start,le_rfl,G.proper.le⟩
    rw [G.first_parameter] at H
    exact (congrArg h H).symm.trans (hh 0)
  have hEnd : h (g G.stop) = (1,0) := by
    have H := G.factor ⟨G.stop,G.proper.le,le_rfl⟩
    rw [G.last_parameter] at H
    exact (congrArg h H).symm.trans (hh 1)
  have hY (t : ShortcutTime) (ht : t ∈ Icc G.start G.stop) : (h (g t)).2 = 0 := by
    rw [← G.factor ⟨t,ht⟩,hh]
  refine ⟨Q,hMargin₀,hMargin₁,?_⟩
  filter_upwards [eventually_uniform_chart hLim hB h (half_pos hr)] with n hn
  let f (t : ShortcutTime) := (h (F n t)).1
  have hf : Continuous f := continuous_fst.comp (h.continuous.comp (F n).continuous)
  have hs : f G.start < r := by
    have H := hn G.start
    rw [hStart] at H
    change max (dist (f G.start) 0) _ < r/2 at H
    have K := (le_max_left _ _).trans_lt H
    rw [Real.dist_eq,sub_zero] at K
    linarith only [le_abs_self (f G.start),K,hr]
  have ht : 1-r < f G.stop := by
    have H := hn G.stop
    rw [hEnd] at H
    change max (dist (f G.stop) 1) _ < r/2 at H
    have K := (le_max_left _ _).trans_lt H
    rw [Real.dist_eq] at K
    linarith only [neg_le_abs (f G.stop-1),K,hr]
  have hNear (t : ShortcutTime) (ht : t ∈ Icc G.start G.stop) : |(h (F n t)).2| < r := by
    have H := hn t
    change max (dist (h (F n t)).1 (h (g t)).1) (dist (h (F n t)).2 (h (g t)).2) < r/2 at H
    have H' := (le_max_right _ _).trans_lt H
    rw [hY t ht,Real.dist_eq,sub_zero] at H'
    linarith only [H',hr]
  obtain ⟨s,t,hs',hst,ht',hLeft,hRight,hBetween⟩ := exists_strip_passage f hf G.proper.le Q.left_lt_right hs ht
  have hVertical (u : ShortcutTime) (hu : u ∈ Icc s t) : |(Q.chart (F n u)).2| < Q.halfWidth :=
    hNear u ⟨hs'.trans hu.1,hu.2.trans ht'⟩
  exact ⟨s,t,⟨hst,⟨hLeft,(hVertical _ ⟨le_rfl,hst.le⟩).le⟩,
    ⟨hRight,(hVertical _ ⟨hst.le,le_rfl⟩).le⟩,fun u hu => ⟨(hBetween u hu).1,(hBetween u hu).2,
      (hVertical u hu).le⟩⟩,hVertical⟩

#print axioms exists_fixed_quad_crossed_by_late_approximants

end KiwiLean.R404
