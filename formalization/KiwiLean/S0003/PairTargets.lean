import KiwiLean.S0003.ShrunkPair

/-! Sufficient geometric data for the additional-site bound.
The ball capacities here are unscaled. Only the distinguished
group needs the two-ball increment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter MeasureTheory Polar Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → Mesh α} {distances : ι → α → α → ℝ}
    {ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

theorem pair_targets (hd : 0 < d) (zp : 0 ≤ ζ) (kp : 0 < κ)
    (hr : Tendsto r l (𝓝[>] 0))
    (pairs : ∀ k : ℕ, ∃ C H U c : ℝ, 0 ≤ H ∧ 0 < c ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ j : s, ∀ y ∈ (D i).earlier j,
        let u := level d a (r i) x
        let ρ := shrunkRadius (r i) u ζ
        let m := κ * ρ^(d-2)
        let h := distances i j y
        0 ≤ h ∧ ∃ sizes : s → ℝ, (∑ z, sizes z) ≤ U*r i^(d-2) ∧
          (∀ z, m ≤ sizes z) ∧ m * (1+c*min (h/ρ) 1) ≤ sizes j ∧
          ∃ f : Killed F sizes (d-2) V g C H J (r i), f.path 1 ≤ 1 ∧
            f.path (V*u/(κ*r i^(d-2))) = (P i).real (joint (A i) (insert y s))) :
    ExtraTargets F E P A D
      (fun i j y => scaledDist (r i) (level d a (r i) x) (distances i j y))
      d ζ V g κ J a x r l := by
  intro k
  obtain ⟨C,H,U,c,hp,cp,h⟩ := pairs k
  refine ⟨C,H,U,gainRate d c,hp,gainRate_pos d cp,?_⟩
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large hd hr a)
  filter_upwards [h,hr.eventually self_mem_nhdsWithin,
    large.eventually (eventually_gt_atTop (2*ζ))] with i hi rp hu
  intro s hs j y hy
  obtain ⟨sn,sizes,bound,floor,gain,f,one,ev⟩ := hi s hs j y hy
  have pos : 0 < r i := rp
  have up : 0 < level d a (r i) x := lt_of_le_of_lt (by positivity) hu
  refine ⟨sizes,bound,fun z => ?_,(scaled_pair d pos kp up zp hu.le cp sn).trans gain,
    ⟨⟨f,ev,?_⟩⟩⟩
  · rw [scaled_ball d κ _ _ up]
    exact floor z
  exact abs_le.mpr ⟨by linarith [f.observation.positive 1 zero_le_one],by linarith⟩

#print axioms pair_targets
end KiwiLean.S0003.Green
