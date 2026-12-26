import KiwiLean.S0003.ComparisonSmall
import KiwiLean.S0003.ScaledGroups
import KiwiLean.S0003.GreenTarget

/-! The local capacities may also be supplied by a separate
variational problem. Agreement of the integrated exponents to o(1)
on each fixed layer is sufficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Set Filter Real MeasureTheory Arrangement Polar Rayleigh
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → α → Chart d}
    {T : Finset (Label d) → ι → α → Finset α}
    {c ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

def ApproxTargets (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E : ι → Experiment α Ω) (P : ι → Measure Ω) (A : ι → α → Set Ω)
    (D : ι → α → Chart d) (T : Finset (Label d) → ι → α → Finset α)
    (c ζ V g κ J a x : ℝ) (r : ι → ℝ) (l : Filter ι) :=
  ∀ k : ℕ, 0 < k → ∀ S, ∃ C H B U : ℝ, 0 ≤ H ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      ∃ v : s → Coord d → α, (∀ j : s, T S i j = (testOffsets c S).image (v j)) ∧
      ∀ Y : s → Finset (Coord d), (∀ j, Y j ⊆ testOffsets c S) →
        let u := level d a (r i) x
        let m := κ*r i^(d-2)
        ∃ sizes : s → ℝ, (∑ j, sizes j) ≤ U*r i^(d-2) ∧
          |(∑ j, sizes j)*u/m - totalCost s (D i) Y u ζ| ≤ η ∧
          Nonempty (Target F sizes (d-2) V g C H J (r i) (V*u/m) (B*√(r i^(d-2)))
            ((P i).real (joint (A i) (Mesh.additions s v Y))))

theorem approx_groups (hd : 3 ≤ d) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0))
    [∀ i, IsProbabilityMeasure (P i)]
    (targets : ApproxTargets F E P A D T c ζ V g κ J a x r l) :
    GroupEstimate E P A D T c ζ (fun i => level d a (r i) x) l := by
  intro k S ε he
  by_cases hk : k = 0
  · subst k
    refine Eventually.of_forall fun i s hs => ?_
    rw [Mesh.layer_zero,Finset.mem_singleton] at hs
    subst s
    obtain ⟨v,q⟩ := empty_offsets c ζ (level d a (r i) x) S (A i) (D i) (P i) ε he
    exact ⟨v,fun j => False.elim (Finset.notMem_empty _ j.property),q⟩
  obtain ⟨C,H,B,U,hp,record⟩ := targets k (Nat.pos_of_ne_zero hk) S
  have hb : 0 < d-2 := by omega
  have dp : 0 < d := by omega
  have ht := duration_large hr hb dp vp kp a x
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large dp hr a)
  obtain ⟨hRate,hp₀,hδ⟩ := match_scales hr hb dp hj H U V g B κ a x
  have B₀ := relative_budget_limit gp ht hRate hp₀ hδ V C
  have smallErr : Tendsto (fun u : ℝ => u*exp u+(exp u-1)) (𝓝[>] 0) (𝓝 0) := by
    have I : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (I.mul I.rexp).add (I.rexp.sub_const 1)
  have pos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨η,ηp,hη⟩ := (pos.and (smallErr.eventually (gt_mem_nhds he))).exists
  have ep : 0 < η := ηp
  filter_upwards [record η ep,hr.eventually self_mem_nhdsWithin,
    comparison_small hr hb hj H U V g,ht.eventually (eventually_ge_atTop 1),
    hRate.eventually (gt_mem_nhds (show 0 < g/2 by positivity)),
    B₀.eventually (gt_mem_nhds ep),large.eventually (eventually_gt_atTop 0)]
    with i hi rp small time rate bound up
  intro s hs
  have card := ((E i).grid.layer_mem.mp hs).1.2
  let inst : Nonempty s := Finset.nonempty_coe_sort.mpr
    (Finset.card_pos.mp (by omega))
  obtain ⟨v,hv,q⟩ := hi s hs
  refine ⟨v,hv,fun Y hY => ?_⟩
  obtain ⟨sizes,size,gap,⟨f⟩⟩ := q Y hY
  have R := (f.matching rp small.1 hp kp up size small.2.1 small.2.2).relative time rate.le
  rw [← sub_zero ((∑ j, sizes j)*level d a (r i) x/(κ*r i^(d-2)) -
    totalCost s (D i) Y (level d a (r i) x) ζ)] at gap
  have F₀ := relative_exp_error (R.trans bound.le) gap le_rfl
  rw [neg_zero,exp_zero] at F₀
  exact F₀.trans hη.le

#print axioms approx_groups
end KiwiLean.S0003.Green
