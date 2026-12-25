import KiwiLean.R404.RingRoughSupportFloor

/-! A one-sided transfer criterion for the actual ranked probes.
The far mesh cutoff may depend on the individual source quadrilateral.
Both auxiliary radii and both sets of marks may vary with the two
meshes. No comparison for small angular masses is required. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.RingTransfer
open scoped Topology

def compactValues (ρ δ η d w N : ℝ) (Q : Quad) : Set ℝ :=
  {v | ∃ (V : Set Site) (dom : Domain V) (D : Pointed V) (z : Triple),
    Q = D.quad dom z ∧ ∃ p ∈ Icc (d/2) d, ∃ q ∈ Icc w (2*w),
      v = D.compactRing z p q ρ δ η N}

def compactMatch (ρ τ ε d w δ η : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ Q : Quad, Window N Q → 3*τ/2 < mass 1 Q.offsets →
    ∀ᶠ M : ℝ in atTop, ∃ P : Quad, Window M P ∧ mass 1 Q.offsets - τ/4 ≤ mass 1 P.offsets ∧
      ∃ x ∈ compactValues ρ δ η d w N Q, ∃ y ∈ compactValues ρ δ η d w M P, y ≤ x+ε

theorem compact_values_close {ρ τ ε α : ℝ} (rs : ρ ≤ 1/10000) (tp : 0 < τ)
    (ep : 0 < ε) (ap : 0 < α) :
    ∃ d w : ℝ, 0 < d ∧ 8*d ≤ w ∧ w ≤ α ∧ ∀ᶠ N : ℝ in atTop,
      ∀ δ ∈ Icc (0:ℝ) (1/10000), ∀ η : ℝ, ∀ Q : Quad, Window N Q →
        τ ≤ mass 1 Q.offsets → ∀ v ∈ compactValues ρ δ η d w N Q,
          |ringExperiment ρ δ η N Q - v| < ε := by
  obtain ⟨d,w,L,ds,dw,small,price⟩ :=
    Pointed.uniform_compact_ring_experiment (show 0 < τ^3 by positivity) ep ap
  refine ⟨d,w,ds,dw,small,?_⟩
  filter_upwards [eventually_ge_atTop L] with N big
  rintro δ δs η Q win active v ⟨V,dom,D,z,rfl,p,hp,q,hq,rfl⟩
  obtain ⟨a,b,c,u⟩ := active_ring_gaps tp win.1 active
  exact price N big dom win.2.1 win.2.2.le D z a b c u ρ rs δ δs η p hp q hq

theorem supports_via_compact_match {ρ τ ε d w δ η l : ℝ} (tp : 0 < τ) (lp : 0 < l)
    (budget : 12*ε ≤ l*τ)
    (base : ∀ᶠ N : ℝ in atTop, Supports N (2*τ) l (ringExperiment ρ δ η N))
    (close : ∀ᶠ N : ℝ in atTop, ∀ Q : Quad, Window N Q → τ ≤ mass 1 Q.offsets →
      ∀ v ∈ compactValues ρ δ η d w N Q, |ringExperiment ρ δ η N Q - v| < ε)
    (pair : compactMatch ρ τ ε d w δ η) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ K : ℝ, 0 < K →
      Supports M τ K (ringExperiment ρ δ η M) → Supports N (2*τ) K (ringExperiment ρ δ η N) := by
  filter_upwards [pair,base,close,eventually_gt_atTop (0:ℝ)] with N go floorN nearN np
  let m := fun Q : Quad => mass 1 Q.offsets
  let F := ringExperiment ρ δ η N
  have nn (Q : Quad) (win : Window N Q) : 0 ≤ F Q := ring_nonneg np win.1
  by_cases large : ∃ Q : Quad, Window N Q ∧ 2*τ < m Q
  · have cap (Q : Quad) (win : Window N Q) : m Q ≤ 1 :=
      mass_le_one (marked_apart win.1) zero_le_one
    obtain ⟨Q,win,active,witness⟩ := one_witness (Window N) m F tp lp large nn cap
    filter_upwards [go Q win active,close] with M found nearM
    obtain ⟨P,winP,angles,x,hx,y,hy,cmp⟩ := found
    change 3*τ/2 < mass 1 Q.offsets at active
    have low := nearN Q win (by linarith only [active,tp]) x hx
    have high := nearM P winP (by linarith only [active,tp,angles]) y hy
    intro K kp supports
    by_cases kl : l ≤ K
    · refine witness K kl ?_
      change K*(mass 1 Q.offsets - 3*τ/2) ≤ ringExperiment ρ δ η N Q
      linarith only [supports P winP,(abs_lt.mp low).1,(abs_lt.mp high).2,cmp,budget,
        mul_le_mul_of_nonneg_right kl tp.le,mul_le_mul_of_nonneg_left angles kp.le]
    intro R winR
    rcases le_total (2*τ) (mass 1 R.offsets) with pos | neg
    · exact (mul_le_mul_of_nonneg_right (le_of_not_ge kl) (sub_nonneg.mpr pos)).trans (floorN R winR)
    exact (mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr neg)).trans (nn R winR)
  refine Eventually.of_forall fun _ _ kp _ Q win => ?_
  have nonpos : m Q ≤ 2*τ := le_of_not_gt fun active => large ⟨Q,win,active⟩
  exact (mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr nonpos)).trans (nn Q win)

#print axioms compact_values_close
#print axioms supports_via_compact_match
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
