import KiwiLean.R404.RingRoughPositivePrice

/-! Strict buffers for both marked positive tests. Only compact disks
and ports are compared, and the target square has half the width of
the source square. The same conditioning annulus is used in each test. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def bufferedValues (ρ δ η d w N : ℝ) (Q : Quad) : Set (ℝ × ℝ) :=
  {v | ∃ (V : Set Site) (dom : Domain V) (D : Pointed V) (z : Triple),
    Q = D.quad dom z ∧ ∃ p ∈ Icc (d/2) d, ∃ q ∈ Icc w (2*w),
      v = (deepPrice D z p q ρ δ η N true, deepPrice D z (3*d/2-p) (3*w-q) ρ δ η N false)}

def positiveMatch (ρ τ ε d w δ η : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ Q : Quad, Window N Q → 3*τ/2 < mass 1 Q.offsets →
    ∀ᶠ M : ℝ in atTop, ∃ P : Quad, Window M P ∧ mass 1 Q.offsets - τ/4 ≤ mass 1 P.offsets ∧
      ∃ (V U : Set Site) (dom : Domain V) (rng : Domain U)
        (D : Pointed V) (E : Pointed U) (z t : Triple),
        Q = D.quad dom z ∧ P = E.quad rng t ∧
        deepPrice E t d w ρ (δ/2) η M true ≤ deepPrice D z (d/2) (2*w) ρ δ η N true + ε ∧
        deepPrice D z d w ρ δ η N false ≤ deepPrice E t (d/2) (2*w) ρ (δ/2) η M false + ε

theorem buffered_values_close {ρ τ ε α : ℝ} (rs : ρ ≤ 1/10000) (tp : 0 < τ)
    (ep : 0 < ε) (ap : 0 < α) :
    ∃ d w : ℝ, 0 < d ∧ 8*d ≤ w ∧ w ≤ α ∧ ∀ᶠ N : ℝ in atTop,
      ∀ δ ∈ Icc (0:ℝ) (1/10000), ∀ η : ℝ, ∀ Q : Quad, Window N Q →
        τ ≤ mass 1 Q.offsets → ∀ v ∈ bufferedValues ρ δ η d w N Q,
          |ringExperiment ρ δ η N Q - (v.1-v.2)| < ε := by
  let c := ε/2/2^(5/4:ℝ)
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨d,w,L,ds,dw,small,price⟩ :=
    Pointed.critical_interior_read (show 0 < τ^3 by positivity) cp ap
  refine ⟨d,w,ds,dw,small,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (20000:ℝ)] with N big np
  rintro δ δs η Q win active v ⟨V,dom,D,z,rfl,p,hp,q,hq,rfl⟩
  obtain ⟨a,b,k,u⟩ := active_ring_gaps tp win.1 active
  have pay := price dom (big.trans win.2.1) D z a b k u
  have first := deep_price_error dom D cp pay np win.2.1 win.2.2.le rs δs.1 δs.2 η hp.2 hq true
  have second := deep_price_error dom D cp pay np win.2.1 win.2.2.le rs δs.1 δs.2 η
    (show 3*d/2-p ≤ d by linarith only [hp.1])
    (show 3*w-q ∈ Icc w (2*w) by constructor <;> linarith only [hq.1,hq.2]) false
  have eq : c*2^(5/4:ℝ) = ε/2 := div_mul_cancel₀ _ (by positivity)
  rw [price_difference]
  dsimp only
  rw [abs_lt] at first second ⊢
  constructor <;> linarith only [first.1,first.2,second.1,second.2,eq]

theorem half_square_error (charts : DomainCharts) {ρ ε : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ Q, Window N Q → |ringExperiment ρ δ η N Q - ringExperiment ρ (δ/2) η N Q| ≤ ε := by
  obtain ⟨d,dp,order⟩ := disk_order charts
  let c := d/ρ^(5/4:ℝ)/2
  have cp : 0 < c := by unfold c; positivity
  have low := (order.dilate rp).lower c (half_lt_self (by positivity))
  have app := ring_accurate charts dp order rp rs (c*ε/2) (by positivity)
  have lim : Tendsto (fun δ : ℝ => δ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div,id_eq] using
        ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _) |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).div_const (2:ℝ)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact half_pos (show 0 < x from hx)
  filter_upwards [app,lim.eventually app] with δ first second
  filter_upwards [first,second] with η a b
  filter_upwards [a,b,low] with N u v lo
  intro Q win
  have bound : c < diskMass ρ N := lo
  apply le_of_mul_le_mul_left _ (cp.trans bound)
  conv_lhs => lhs; rw [← abs_of_pos (cp.trans bound)]
  rw [← abs_mul,mul_sub]

  rw [abs_le]
  constructor <;>
  linarith only [(abs_le.mp (u Q win)).1,(abs_le.mp (u Q win)).2,
    (abs_le.mp (v Q win)).1,(abs_le.mp (v Q win)).2,mul_le_mul_of_nonneg_right bound.le ep.le]

#print axioms buffered_values_close
#print axioms half_square_error
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
