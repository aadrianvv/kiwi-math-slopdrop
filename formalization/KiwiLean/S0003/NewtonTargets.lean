import KiwiLean.S0003.ScaledPrices
import KiwiLean.S0003.ApproxGroups
import KiwiLean.S0003.NewtonClose

/-! Newtonian variant of the separated-cluster test. The reference
capacity is the actual capacity of the finite union of balls.
The target family may choose its Green representation separately
for each pattern. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Set Filter Real MeasureTheory Arrangement Polar Rayleigh
open scoped ENNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → α → Chart d}
    {T : Finset (Label d) → ι → α → Finset α}
    {c ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

def NewtonTargets (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E : ι → Experiment α Ω) (P : ι → Measure Ω) (A : ι → α → Set Ω)
    (D : ι → α → Chart d) (T : Finset (Label d) → ι → α → Finset α)
    (c ζ V g κ J a x : ℝ) (r : ι → ℝ) (l : Filter ι) :=
  ∀ k : ℕ, 0 < k → ∀ S, ∃ C H B : ℝ, 0 ≤ H ∧
    ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      ∃ v : s → Coord d → α, (∀ j : s, T S i j = (testOffsets c S).image (v j)) ∧
      ∀ Y : s → Finset (Coord d), (∀ j, Y j ⊆ testOffsets c S) →
        let u := level d a (r i) x
        ∀ b : s → ℝ, (∀ j, 0 < b j) →
          (∀ j : s, Newton.capacity (Newton.offsetUnion (D i j) (Y j) u ζ (r i)) =
            ENNReal.ofReal (b j)) →
          Nonempty (Target F (fun j => κ*b j) (d-2) V g C H J (r i)
            (V*u/(κ*r i^(d-2))) (B*√(r i^(d-2)))
            ((P i).real (joint (A i) (Mesh.additions s v Y))))

theorem newton_targets (hd : 3 ≤ d) (zp : 0 ≤ ζ) (kp : 0 < κ)
    (hr : Tendsto r l (𝓝[>] 0))
    {K : Set (Chart d)} (hc : IsCompact K)
    (charts : ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites, D i j ∈ K)
    (first : Newton.FirstOrder d ζ)
    (targets : NewtonTargets F E P A D T c ζ V g κ J a x r l) :
    ApproxTargets F E P A D T c ζ V g κ J a x r l := by
  intro k hk S
  obtain ⟨C,H,B,hp,record⟩ := targets k hk S
  obtain ⟨R,br,b⟩ := charts_bounded hc (cluster (testOffsets c S)) ζ
  refine ⟨C,H,B,k*(2*κ),hp,fun η ep => ?_⟩
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large (by omega : 0 < d) hr a)
  have kp' : 0 < (k:ℝ) := by positivity
  have price := Newton.price_close hd zp br first (div_pos ep kp')
  filter_upwards [record,charts,hr.eventually self_mem_nhdsWithin,
    large.eventually price] with i hi chart rp small
  intro s hs
  obtain ⟨⟨sub,card⟩,_⟩ := (E i).grid.layer_mem.mp hs
  obtain ⟨v,hv,m⟩ := hi s hs
  refine ⟨v,hv,fun Y hY => ?_⟩
  have pos : 0 < r i := rp
  have approximants (j : s) := small (D i j) (Y j) (fun y hy =>
    b _ (chart _ (sub j.property)) y (Finset.insert_subset_insert 0 (hY j) hy)) (r i) pos
  choose q qp bound cap close using approximants
  have L := scaled_prices s (D i) Y q kp pos bound close
  rw [card,mul_div_cancel₀ _ kp'.ne'] at L
  exact ⟨fun j => κ * (r i^(d-2) * q j),L.1,L.2,
    m Y hY _ (fun j => mul_pos (pow_pos pos _) (qp j)) cap⟩

#print axioms newton_targets
end KiwiLean.S0003.Green
