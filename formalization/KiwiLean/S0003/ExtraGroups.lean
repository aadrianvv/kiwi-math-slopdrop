import KiwiLean.S0003.ExtraPrice
import KiwiLean.S0003.LocalOffsets

/-! Joint vacancy of k separated groups with an extra nearby site.
A capacity increment at a single group gives exponential suppression
in its scaled distance, without a restriction on the starting point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter MeasureTheory Polar Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → Mesh α} {distScale : ι → α → α → ℝ}
    {ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

def ExtraTargets (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E : ι → Experiment α Ω) (P : ι → Measure Ω) (A : ι → α → Set Ω)
    (D : ι → Mesh α) (distScale : ι → α → α → ℝ)
    (d : ℕ) (ζ V g κ J a x : ℝ) (r : ι → ℝ) (l : Filter ι) :=
  ∀ k : ℕ, ∃ C H U b : ℝ, 0 ≤ H ∧ 0 < b ∧
    ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ j : s, ∀ y ∈ (D i).earlier j,
      let u := level d a (r i) x
      let m := κ * r i^(d-2)
      let base := baseCost d u ζ
      ∃ sizes : s → ℝ, (∑ z, sizes z) ≤ U*r i^(d-2) ∧
        (∀ z, m * (base/u) ≤ sizes z) ∧
        m * (base/u + b*distScale i j y/u) ≤ sizes j ∧
        Nonempty (Target F sizes (d-2) V g C H J (r i) (V*u/m) 1
          ((P i).real (joint (A i) (insert y s))))

theorem extra_groups (hd : 3 ≤ d) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0))
    (scale : ∀ᶠ i in l, (E i).cap = exp (-baseCost d (level d a (r i) x) ζ))
    (targets : ExtraTargets F E P A D distScale d ζ V g κ J a x r l) :
    ∀ k : ℕ, ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ j ∈ s, ∀ y ∈ (D i).earlier j,
        (P i).real (joint (A i) (insert y s)) ≤
          (E i).cap^k * (C * exp (-b * distScale i j y)) := by
  intro k
  obtain ⟨C,H,U,b,hp,bp,record⟩ := targets k
  refine ⟨b,3,bp,by norm_num,?_⟩
  have hb : 0 < d-2 := by omega
  have dp : 0 < d := by omega
  have ht := duration_large hr hb dp vp kp a x
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large dp hr a)
  obtain ⟨hRate,_,hδ⟩ := match_scales hr hb dp hj H U V g 0 κ a x
  have B := unit_budget V C gp ht hRate hδ
  filter_upwards [record,scale,hr.eventually self_mem_nhdsWithin,
    comparison_small hr hb hj H U V g,ht.eventually (eventually_ge_atTop 1),
    hRate.eventually (gt_mem_nhds (show 0 < g/2 by positivity)),B,
    large.eventually (eventually_gt_atTop 0)] with i hi eq rp small time rate bound up
  intro s hs j hj y hy
  let z : s := ⟨j,hj⟩
  let inst : Nonempty s := ⟨z⟩
  obtain ⟨sizes,size,floor,gain,⟨f⟩⟩ := hi s hs z y hy
  have pos : 0 < r i := rp
  have R := (f.matching pos small.1 hp kp up size small.2.1 small.2.2).relative time rate.le
  have M := extra_price z sizes pos kp up floor gain
  rw [((E i).grid.layer_mem.mp hs).1.2] at M
  rw [eq]
  exact gain_upper (R.trans bound) M

#print axioms extra_groups
end KiwiLean.S0003.Green
