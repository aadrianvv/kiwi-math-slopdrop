import KiwiLean.S0003.UpperTargets
import KiwiLean.S0003.ShrunkPair
import KiwiLean.S0003.AtlasSample

/-! Fringe events with a definite fractional two-ball gain.
This is the nearby-tuple bound for the Poisson estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter MeasureTheory Polar Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {G : ι → Mesh α}
    {ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

theorem fringe_upper (hd : 3 ≤ d) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0))
    (scale : ∀ᶠ i in l, (E i).cap = exp (-corrected d a (r i) x ζ))
    (models : ∀ k : ℕ, ∃ C H U b : ℝ, 0 ≤ H ∧ 0 < b ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ y ∈ (E i).grid.fringe s,
        (G i).Apart (insert y s) →
        let u := level d a (r i) x
        let m := κ * shrunkRadius (r i) u ζ ^ (d-2)
        ∃ sizes : s → ℝ, (∑ z, sizes z) ≤ U*r i^(d-2) ∧
          (∀ z, m ≤ sizes z) ∧ (∃ j, m * (1+b) ≤ sizes j) ∧
          ∃ f : Killed F sizes (d-2) V g C H J (r i), f.path 1 ≤ 1 ∧
            f.path (V*u/(κ*r i^(d-2))) = (P i).real (joint (A i) (insert y s))) :
    ∀ k : ℕ, ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ y ∈ (E i).grid.fringe s,
        (G i).Apart (insert y s) →
        (P i).real (joint (A i) (insert y s)) ≤
          (E i).cap^k * (C * exp (-b * corrected d a (r i) x ζ)) := by
  intro k
  obtain ⟨C,H,U,b,hp,bp,model⟩ := models k
  refine ⟨b,3,bp,by norm_num,?_⟩
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large (by omega : 0 < d) hr a)
  filter_upwards [hr.eventually self_mem_nhdsWithin,large.eventually (eventually_gt_atTop 0),
    scale,model,upper F α hd vp gp kp hj hr C U a x hp] with i rp up eq m h
  intro s hs y hy apart
  obtain ⟨sizes,size,floor,⟨j,gain⟩,f,one,ev⟩ := m s hs y hy apart
  have pos : 0 < r i := rp
  have H := h s ⟨j,j.property⟩ sizes size f one
  rw [ev] at H
  let u := level d a (r i) x
  let q := baseCost d u ζ
  have B := extra_price (β := d-2) (base := q) (b := b) (y := q)
    j sizes pos kp up (fun z => by rw [scaled_ball d κ _ _ up];exact floor z)
    (by
      rw [show q/u + b*q/u = q/u*(1+b) by ring,← mul_assoc,scaled_ball d κ _ _ up]
      exact gain)
  rw [((E i).grid.layer_mem.mp hs).1.2] at B
  rw [eq]
  apply H.trans
  rw [← exp_nat_mul,mul_left_comm _ (3:ℝ),← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
  change -_ ≤ (k:ℝ) * -q + -b * q
  linarith

#print axioms fringe_upper
end KiwiLean.S0003.Green
