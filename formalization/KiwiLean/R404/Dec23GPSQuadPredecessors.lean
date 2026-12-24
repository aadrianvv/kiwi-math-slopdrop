import KiwiLean.R404.Dec23GPSQuadComparison

/-! Every global chart quad is approached by genuinely easier ones: move
its ends inward and widen its lateral sides in its *own* chart. This
verifies the order approximation behind the compact metrizable state, not
an assumption that representative quads generate a metrizable topology. -/
noncomputable section
open Real Set TopologicalSpace Filter
open scoped Topology
namespace KiwiLean.R404.GPSQuad
variable {X : Type*} [TopologicalSpace X]

def margin (q : Quad X) (t : ℝ) : ℝ := min 1 (max 0 t)*(q.right-q.left)/4

theorem margin_nonneg (q : Quad X) (t : ℝ) : 0 ≤ margin q t := by
  unfold margin
  exact div_nonneg (mul_nonneg (le_min zero_le_one (le_max_left _ _)) (sub_nonneg.mpr q.left_lt_right.le)) (by norm_num)

theorem margin_pos (q : Quad X) {t : ℝ} (ht : 0 < t) : 0 < margin q t := by
  unfold margin
  exact div_pos (mul_pos (lt_min zero_lt_one (ht.trans_le (le_max_right _ _))) (sub_pos.mpr q.left_lt_right)) (by norm_num)

theorem margin_le (q : Quad X) (t : ℝ) : margin q t ≤ (q.right-q.left)/4 := by
  unfold margin
  gcongr
  exact mul_le_of_le_one_left (sub_nonneg.mpr q.left_lt_right.le) (min_le_left _ _)

def padded (q : Quad X) (t : ℝ) : Quad X where
  chart := q.chart
  left := q.left+margin q t
  right := q.right-margin q t
  halfWidth := q.halfWidth+margin q t
  left_lt_right := by linarith [margin_le q t, q.left_lt_right]
  width_pos := add_pos_of_pos_of_nonneg q.width_pos (margin_nonneg q t)

theorem padded_zero (q : Quad X) : padded q 0 = q := by
  cases q
  simp [padded, margin]

theorem continuous_padded (q : Quad X) : Continuous (padded q) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ => ((⟨q.chart,q.chart.continuous⟩ : C(X,ℝ×ℝ)),
    (⟨q.chart.symm,q.chart.symm.continuous⟩ : C(ℝ×ℝ,X)),q.left+margin q t,q.right-margin q t,q.halfWidth+margin q t))
  unfold margin
  fun_prop

theorem robust_padded (q : Quad X) {t : ℝ} (ht : 0 < t) : Robust (padded q t) q := by
  obtain mp := margin_pos q ht
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have e : (q.chart x).1 = q.left := hx.1
    change (q.chart x).1 < q.left+margin q t
    linarith
  · intro x hx
    have e : (q.chart x).1 = q.right := hx.1
    change q.right-margin q t < (q.chart x).1
    linarith
  · intro x hx
    exact hx.2.2.trans_lt (lt_add_of_pos_right _ mp)

instance [LocallyCompactSpace X] : GPSHereditary.Approximating (@Robust X _) where
  above_open x := (open_robust (X:=X)).preimage (continuous_const.prodMk continuous_id)
  below_open x := (open_robust (X:=X)).preimage (continuous_id.prodMk continuous_const)
  below_approaches x := by
    have h : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by simp only [closure_Ioi,mem_Ici,le_refl]
    have inC := mem_closure_image ((continuous_padded x).continuousAt (x:=(0:ℝ))) h
    rw [padded_zero] at inC
    have sub : padded x '' Ioi (0:ℝ) ⊆ {y | Robust y x} := by
      rintro _ ⟨t,ht,rfl⟩
      exact robust_padded x ht
    exact closure_mono sub inC

abbrev CanonicalState (X : Type*) [TopologicalSpace X] := GPSHereditary.State (@Robust X _)

theorem quad_state_compact_metric [LocallyCompactSpace X] [SecondCountableTopology X] :
    CompactSpace (CanonicalState X) ∧ MetrizableSpace (CanonicalState X) ∧ SecondCountableTopology (CanonicalState X) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

#print axioms robust_padded
#print axioms quad_state_compact_metric
end KiwiLean.R404.GPSQuad
