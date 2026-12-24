import KiwiLean.R404.AmplitudeRings
import KiwiLean.R404.AmplitudeCounted

/-! # Convergence from ordinary annular tests on the critical lattice

All conditioning events now ask for alternating colored arms crossing
ordinary annuli. The observations consist of solid square changes,
crossings and counts of spanning components. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open KiwiLean.R398.Arm.Transform.Stop.Peel Fill Bridge
open PivotalAngle.Amplitude

def ringCount {k : ℕ} (e γ ρ δ η : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.probe (Rim.rings (ρ*R) ⌊η*R⌋₊ A) (countPlate S γ p A ⌊δ*R⌋₊ (microRadius e R) B n)

def RingTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
          ∀ᶠ p : ℕ × ℕ in atTop,
            ringCount e γ ρ δ η S B y t p.1 ≤ ringCount e γ ρ δ η S B y u p.2 + ε

theorem count_of_rings {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts) {e : ℝ} (input : RingTests e) : CountTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono fun γ g B k t u tp tu u1 => ?_
  have gp : 0 < γ := g.2
  filter_upwards [g.1 B k t u tp tu u1] with y test
  intro inj
  obtain ⟨ρ,pos,small,dist,ok⟩ := test inj
  refine ⟨ρ,pos,small,dist,fun ε hp => ?_⟩
  have cp : 0 < ε/3 := by positivity
  refine (ok _ cp).mono fun δ good => ?_
  refine (good.and_eventually (Rim.compare dp order charts pos k cp)).mono fun η h => ?_
  have cmp (p : ℝ) : ∀ᶠ n in atTop,
      |counted e γ ρ δ η S B y p n - ringCount e γ ρ δ η S B y p n| ≤ ε/3 := by
    filter_upwards [mesh_big.eventually h.2,separated_disks gp pos dist] with n mix sep
    exact mix (Finset.card_image_le.trans (by simp)) sep _
  filter_upwards [h.1,left_mesh.eventually (cmp t),right_mesh.eventually (cmp u)] with p across l r
  linarith only [across,(abs_le.mp l).2,(abs_le.mp r).1]

theorem snapshot_of_ring_tests (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (angular : Stable (ringExperiment ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨c,cp,sharp⟩ := sharp_of_rings charts pos small angular
  exact snapshot_of_conditional cp sharp ((input.and_eventually self_mem_nhdsWithin).mono fun _ h =>
    conditional_of_count cp sharp.powerOrder charts h.2 (count_of_rings cp sharp.powerOrder charts h.1))

#print axioms snapshot_of_ring_tests
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
