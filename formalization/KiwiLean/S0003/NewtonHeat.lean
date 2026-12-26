import KiwiLean.S0003.NewtonTargets
import KiwiLean.S0003.HeatTargets

/-! Initial hitting estimates with Newtonian reference capacities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Set Filter Real MeasureTheory Arrangement Polar Rayleigh
open scoped Topology ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι M : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}

variable [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {E : ι → Experiment α Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ → M} {ν : Measure M} [IsFiniteMeasure ν] {w : M}
    {D : ι → α → Chart d} {z : ι → α → M}
    {T : Finset (Label d) → ι → α → Finset α}
    {c ζ V g κ J a x A B b : ℝ} {r ρ : ι → ℝ} {l : Filter ι}

theorem newton_heat (W : HeatPath P X ν w (d-2) A B b)
    (hr : Tendsto r l (𝓝[>] 0)) (scale : ∀ᶠ i in l, ρ i ≤ r i)
    (models : ∀ k : ℕ, 0 < k → ∀ S, ∃ C H : ℝ, 0 ≤ H ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
        ∃ v : s → Coord d → α, (∀ j : s, T S i j = (testOffsets c S).image (v j)) ∧
        ∀ Y : s → Finset (Coord d), (∀ j, Y j ⊆ testOffsets c S) →
          (∀ j ∈ Mesh.additions s v Y, √(r i) ≤ dist w (z i j)) ∧
          ∀ prices : s → ℝ, (∀ j, 0 < prices j) →
          (∀ j : s, Newton.capacity
            (Newton.offsetUnion (D i j) (Y j) (level d a (r i) x) ζ (r i)) =
              ENNReal.ofReal (prices j)) →
          ∃ f : Killed F (fun j => κ*prices j)
            (d-2) V g C H J (r i), ∀ t, 1 ≤ t →
            f.path t = P.real (joint (fun j => vacancy X t (ρ i) (z i j))
              (Mesh.additions s v Y)))
    (duration : Tendsto (fun i => V*level d a (r i) x/(κ*r i^(d-2))) l atTop) :
    NewtonTargets F E (fun _ => P)
      (fun i j => vacancy X (V*level d a (r i) x/(κ*r i^(d-2))) (ρ i) (z i j))
      D T c ζ V g κ J a x r l := by
  intro k hk S
  obtain ⟨C,H,hp,m⟩ := models k hk S
  let L := k + k * (testOffsets c S).card
  refine ⟨C,H,L * |exitCoeff (d-2) A B b|,hp,?_⟩
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds (show (0:ℝ) < 1/36 by norm_num)),
    scale,m,duration.eventually (eventually_ge_atTop 1)] with i rp small hi hm ht
  intro s hs
  obtain ⟨v,hv,q⟩ := hm s hs
  refine ⟨v,hv,fun Y hY => ?_⟩
  intro u prices pos cap
  obtain ⟨far,model⟩ := q Y hY
  obtain ⟨f,path⟩ := model prices pos cap
  refine ⟨⟨f,path _ ht,?_⟩⟩
  rw [path 1 le_rfl]
  apply (W.one_unit rp small.le hi far).trans
  have hc : (Mesh.additions s v Y).card ≤ L := by
    unfold L
    rw [← ((E i).grid.layer_mem.mp hs).1.2]
    exact additions_card s v Y hY
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (abs_nonneg _))

#print axioms newton_heat
end KiwiLean.S0003.Green
