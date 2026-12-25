import KiwiLean.R404.RingRoughPhysicalSharp
import KiwiLean.R404.Dec25CorridorRankedRingFloor

/-! Conditional comparisons from ordinary joint probabilities.
The denominator itself is a joint test with trivial ports at zero.
Its strict lower bound follows from the rectangle construction. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open GPSPlane.Cutoff.Moment RimRead
open scoped Topology

def jointPanel (ρ δ η r : ℝ) (T : Fin 3 → Set ℂ) (b : Bool) (N : ℝ) : ℝ :=
  let S := physicalPanel r N T
  Bridge.mass (Rim.rings (ρ*N) ⌊η*N⌋₊ {0} ∩
    {ω | across (openSites (square ⌊δ*N⌋₊ b ω) ∩ S 0) (S 1) (S 2)})

def JointPanelLimits (ρ δ η r : ℝ) (A : Set ℂ) : Prop :=
  ∀ T : Fin 3 → Set ℂ, (∀ i, T i ⊆ A) → ∀ b : Bool, ∃ l : ℝ,
    Tendsto (jointPanel ρ δ η r T b) atTop (𝓝 l)

theorem origin_joint (ρ δ η N : ℝ) {r : ℝ} (rp : 0 < r) :
    jointPanel ρ δ η r (fun _ => {0}) true N =
      Bridge.mass (Rim.rings (ρ*N) ⌊η*N⌋₊ {0}) := by
  let S := physicalPanel r N (fun _ => {0})
  have hit (i : Fin 3) : (0:Site) ∈ S i := by
    refine ⟨0,rfl,?_⟩
    simpa only [show center 0=0 from norm_eq_zero.mp ((center_norm 0).trans euclideanRadius_zero),zero_div,dist_self] using rp
  have yes (ω : Config) : across (openSites (square ⌊δ*N⌋₊ true ω) ∩ S 0) (S 1) (S 2) := by
    refine ⟨0,hit 1,0,hit 2,Walk.refl ⟨?_,hit 0⟩⟩
    simp [openSites,square,boxAround,latticeDist_self]
  unfold jointPanel
  exact congrArg Bridge.mass (inter_eq_self_of_subset_left fun ω _ => yes ω)

theorem panel_limit (charts : DomainCharts) {ρ δ η r : ℝ} (ip : 0 < η) (thin : 2*η < ρ)
    (rp : 0 < r) {A : Set ℂ} (zero : 0 ∈ A) (input : JointPanelLimits ρ δ η r A)
    (T : Fin 3 → Set ℂ) (sub : ∀ i, T i ⊆ A) (b : Bool) :
    ∃ l : ℝ, Tendsto (fun N => panelPrice ρ δ η N b (physicalPanel r N T)) atTop (𝓝 l) := by
  obtain ⟨c,cp,floor⟩ := Seam.Arms.ranked_rings_floor_from_rectangles charts ip thin 1
  obtain ⟨m,base⟩ := input (fun _ => {0}) (fun _ => singleton_subset_iff.mpr zero) true
  have den : Tendsto (fun N => Bridge.mass (Rim.rings (ρ*N) ⌊η*N⌋₊ {0})) atTop (𝓝 m) :=
    base.congr fun N => origin_joint ρ δ η N rp
  have low : c ≤ m := by
    apply ge_of_tendsto den
    filter_upwards [floor] with N pay
    exact pay {0} (by simp) (by simp)
  obtain ⟨u,price⟩ := input T sub b
  exact ⟨u/m,price.div den (cp.trans_le low).ne'⟩

theorem panel_half (ρ η : ℝ) {δ N : ℝ} (dp : 0 < δ) (np : 0 < N) (S : PathPanel) :
    panelPrice ρ (δ/2) η N true S ≤ panelPrice ρ δ η N true S ∧
    panelPrice ρ δ η N false S ≤ panelPrice ρ (δ/2) η N false S := by
  have sub : boxAround 0 ⌊δ/2*N⌋₊ ⊆ boxAround 0 ⌊δ*N⌋₊ := by
    intro x hx
    exact (show latticeDist 0 x ≤ ⌊δ/2*N⌋₊ from hx).trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (half_lt_self dp).le np.le))
  constructor
  · refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl ?_))
      (Bridge.mass_nn _)
    rintro ω ⟨x,hx,y,hy,path⟩
    refine ⟨x,hx,y,hy,path.mono (inter_subset_inter ?_ Subset.rfl)⟩
    intro v hv
    by_cases inV : v ∈ boxAround 0 ⌊δ*N⌋₊
    · simp [openSites,square,inV]
    simpa [openSites,square,inV,mt (@sub v) inV] using hv
  refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl ?_))
    (Bridge.mass_nn _)
  rintro ω ⟨x,hx,y,hy,path⟩
  refine ⟨x,hx,y,hy,path.mono (inter_subset_inter ?_ Subset.rfl)⟩
  intro v hv
  by_cases inV : v ∈ boxAround 0 ⌊δ*N⌋₊
  · simp [openSites,square,inV] at hv
  simpa [openSites,square,inV,mt (@sub v) inV] using hv

#print axioms panel_limit
#print axioms panel_half
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
