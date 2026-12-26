import KiwiLean.S0003.UnitBudget

/-! Uniform upper comparison over all finite target families
with a common geometric scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter MeasureTheory Polar
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [MeasurableSpace Ω] {d : ℕ}
    {V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

def Upper (F α : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : ℕ) (V g κ J C H U r u : ℝ) :=
  ∀ s : Finset α, ∀ _ : s.Nonempty, ∀ sizes : s → ℝ,
    (∑ z, sizes z) ≤ U*r^(d-2) →
    ∀ f : Killed F sizes (d-2) V g C H J r, f.path 1 ≤ 1 →
      f.path (V*u/(κ*r^(d-2))) ≤ 3 * exp (-((∑ z, sizes z) * u / (κ*r^(d-2))))

theorem upper (F α : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hd : 3 ≤ d) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0))
    (C U a x : ℝ) {H : ℝ} (hp : 0 ≤ H) :
    ∀ᶠ i in l, Upper F α d V g κ J C H U (r i) (level d a (r i) x) := by
  have hb : 0 < d-2 := by omega
  have dp : 0 < d := by omega
  have ht := duration_large hr hb dp vp kp a x
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large dp hr a)
  obtain ⟨hRate,_,hδ⟩ := match_scales hr hb dp hj H U V g 0 κ a x
  have B := unit_budget V C gp ht hRate hδ
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    comparison_small hr hb hj H U V g,ht.eventually (eventually_ge_atTop 1),
    hRate.eventually (gt_mem_nhds (show 0 < g/2 by positivity)),B,
    large.eventually (eventually_gt_atTop 0)] with i rp small time rate bound up
  intro s hs sizes size f h
  let inst : Nonempty s := Finset.nonempty_coe_sort.mpr hs
  let t := V * level d a (r i) x / (κ*r i^(d-2))
  have hit : |f.path 1 - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [f.observation.positive 1 zero_le_one],by linarith⟩
  let e : Target F sizes (d-2) V g C H J (r i) t 1 (f.path t) := ⟨f,rfl,hit⟩
  have R := (e.matching rp small.1 hp kp up size small.2.1 small.2.2).relative time rate.le
  apply (div_le_iff₀ (exp_pos _)).mp
  linarith [(abs_le.mp (R.trans bound)).2]

#print axioms upper
end KiwiLean.S0003.Green
