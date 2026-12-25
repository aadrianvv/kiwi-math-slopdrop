import KiwiLean.R404.RingRoughPhysicalPanel

/-! Discrete panels of chart centres, and the geometric replication
property used by the fixed physical comparison. This property concerns
only sets of lattice sites, angles and conformal radii. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open GPSPlane.Cutoff.Moment RimRead
open scoped Topology

def chartPanel {V : Set Site} (D : Pointed V) (z : Triple) (p q : ℝ) : PathPanel :=
  let S := V ∩ {x | ‖D.relative (center x)‖ < 1-p}
  ![S,S ∩ D.arcTube 0 (z 0) q,S ∩ D.arcTube (z 1) (z 2) q]

theorem deep_price_panel {V : Set Site} (D : Pointed V) (z : Triple) (p q ρ δ η N : ℝ) (b : Bool) :
    deepPrice D z p q ρ δ η N b =
      panelPrice ρ δ η N b (chartPanel D z p q) * (radius V/N)^(5/4:ℝ) := by
  let S := V ∩ {x | ‖D.relative (center x)‖ < 1-p}
  let P := D.arcTube 0 (z 0) q
  let Q := D.arcTube (z 1) (z 2) q
  have eq (W : Set Site) : across (W ∩ S) P Q ↔ across (W ∩ S) (S ∩ P) (S ∩ Q) := by
    constructor
    · rintro ⟨x,hx,y,hy,path⟩
      exact ⟨x,⟨path.symm.target_mem.2,hx⟩,y,⟨path.target_mem.2,hy⟩,path⟩
    rintro ⟨x,hx,y,hy,path⟩
    exact ⟨x,hx.2,y,hy.2,path⟩
  unfold deepPrice panelPrice
  simp only [inter_assoc]
  exact congrArg (fun E => Bridge.probe (Rim.rings (ρ*N) ⌊η*N⌋₊ {0}) E * (radius V/N)^(5/4:ℝ))
    (Set.ext fun _ => eq _)

def PanelReplicas (τ d w ε : ℝ) : Prop :=
  ∃ B h : ℝ, 0 < h ∧ ∀ᶠ N : ℝ in atTop,
    ∀ Q : Quad, Window N Q → 3*τ/2 < mass 1 Q.offsets →
    ∀ᶠ M : ℝ in atTop, ∃ P : Quad, Window M P ∧ mass 1 Q.offsets - τ/4 ≤ mass 1 P.offsets ∧
      ∃ (V U : Set Site) (dom : Domain V) (rng : Domain U)
        (D : Pointed V) (E : Pointed U) (z t : Triple),
        Q = D.quad dom z ∧ P = E.quad rng t ∧
        |(radius V/N)^(5/4:ℝ)-(radius U/M)^(5/4:ℝ)| ≤ ε ∧
        inBox B M (chartPanel E t d w) ∧ inBox B N (chartPanel D z d w) ∧
        panelRoom h M N (chartPanel E t d w) (chartPanel D z (d/2) (2*w)) ∧
        panelRoom h N M (chartPanel D z d w) (chartPanel E t (d/2) (2*w))

theorem panel_scale {N M u v ε x y : ℝ} (np : 0 < N) (up : N ≤ u) (uu : u < 2*N)
    (yn : y ∈ Icc (0:ℝ) 1) (ep : 0 < ε)
    (scale : |(u/N)^(5/4:ℝ)-(v/M)^(5/4:ℝ)| ≤ ε/2)
    (price : x ≤ y + ε/2/2^(5/4:ℝ)) :
    x*(u/N)^(5/4:ℝ) ≤ y*(v/M)^(5/4:ℝ) + ε := by
  let p := (5/4:ℝ)
  let c := ε/2/2^p
  have cp : 0 < c := by unfold c; positivity
  have pos : 0 < u/N := div_pos (np.trans_le up) np
  have high : (u/N)^p ≤ 2^p := Real.rpow_le_rpow pos.le ((div_le_iff₀ np).mpr uu.le)
    (by unfold p; norm_num)
  have pay : y*((u/N)^p-(v/M)^p) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (abs_le.mp scale).2 yn.1).trans
      (mul_le_of_le_one_left (half_pos ep).le yn.2)
  have low : c*(u/N)^p ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left high cp.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  change x ≤ y+c at price
  change x*(u/N)^p ≤ y*(v/M)^p + ε
  linarith only [pay,low,mul_le_mul_of_nonneg_right price (Real.rpow_nonneg pos.le p)]

#print axioms deep_price_panel
#print axioms panel_scale
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
