import KiwiLean.R404.RingRoughConditionalPrice
import KiwiLean.R404.RingRoughConditioningDisk
import KiwiLean.R404.AmplitudeRings

/-! # The ranked conditional ring experiment on a compact interior disk

The physical square, conditioning annulus and conformal factor are exactly
those of Amplitude.ringExperiment. The error is uniform in the inner
conditioning radius, even if its event probability tends to zero. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open KiwiLean.R404.Triangular.PivotalAngle.Amplitude

def compactRing {V : Set Site} (D : Pointed V) (z : Triple) (p q ρ δ η N : ℝ) : ℝ :=
  Bridge.probe (Rim.rings (ρ*N) ⌊η*N⌋₊ {0})
    (compactTriple V {x | ‖D.relative (center x)‖ < 1-p}
      (D.arcTube 0 (z 0) q) (D.arcTube (z 1) (z 2) q) (boxAround 0 ⌊δ*N⌋₊)) *
    (radius V/N)^(5/4:ℝ)

theorem conditional_compact_read {V : Set Site} (D : Pointed V) (dom : Domain V)
    {z : Triple} {N d w ε : ℝ} (ep : 0 < ε)
    (price : (siteLaw critical).real {ω | ¬ D.interiorRead z d w ω} < ε)
    (dw : 8*d ≤ w) (small : w ≤ 1/16)
    (np : 20000 ≤ N) (size : N ≤ radius V) {ρ δ : ℝ}
    (rs : ρ ≤ 1/10000) (δp : 0 ≤ δ) (δs : δ ≤ 1/10000) (η : ℝ)
    {p q : ℝ} (hp : p ∈ Icc (d/2) d) (hq : q ∈ Icc w (2*w)) :
    let G := Rim.rings (ρ*N) ⌊η*N⌋₊ {0}
    |Bridge.probe G (switched ⌊δ*N⌋₊ (D.quad dom z)) -
      Bridge.probe G (compactTriple V {x | ‖D.relative (center x)‖ < 1-p}
        (D.arcTube 0 (z 0) q) (D.arcTube (z 1) (z 2) q) (boxAround 0 ⌊δ*N⌋₊))| < ε := by
  dsimp only
  have pos : 0 < N := by linarith only [np]
  refine D.interior_probe_error dom ep price (finite_euclideanDisk (ρ*N+2))
    (origin_ring_reads _ _) ?_ ?_
  · intro x hx
    have low : euclideanRadius x < ρ*N+2 := hx
    exact Or.inl (D.physical_center_deep (by
      linarith only [low,np,size,mul_le_mul_of_nonneg_right rs pos.le])).2
  intro ω read
  let S := {x | ‖D.relative (center x)‖ < 1-p}
  have core : D.deepSites d ⊆ S ∪ Vᶜ := by
    intro x hx
    by_cases vx : x ∈ V
    · exact Or.inl (((D.deepSites_iff vx d).mp hx).trans_le (sub_le_sub_left hp.2 1))
    exact Or.inr vx
  have monotone (a b : ℝ) : Monotone (D.arcTube a b) := by
    rintro u v uv x ⟨r,hr,near⟩
    exact ⟨r,hr,near.trans uv⟩
  have eq := D.compact_switch_on_good dom read dw small core
    (monotone _ _ hq.1) (monotone _ _ hq.2) (monotone _ _ hq.1) (monotone _ _ hq.2)
    (D.physical_square_deep pos size δp δs) (fun _ hx _ hy => walk_boxAround hx hy)
  have same : (openSites ω ∩ V) ∩ (S ∪ Vᶜ) = (openSites ω ∩ V) ∩ S := by
    ext x
    by_cases vx : x ∈ V <;> simp [vx]
  unfold compactTriple at eq
  simp only [mem_ofPred_eq,same] at eq
  exact eq

theorem uniform_compact_ring_experiment {g ε α : ℝ} (gp : 0 < g) (ep : 0 < ε) (ap : 0 < α) :
    ∃ d w M : ℝ, 0 < d ∧ 8*d ≤ w ∧ w ≤ α ∧
      ∀ N ≥ M, ∀ {V : Set Site} (dom : Domain V), N ≤ radius V → radius V ≤ 2*N →
      ∀ (D : Pointed V) (z : Triple), g ≤ z 0 → g ≤ z 1-z 0 → g ≤ z 2-z 1 → g ≤ 2*π-z 2 →
      ∀ ρ ≤ (1/10000:ℝ), ∀ δ ∈ Icc (0:ℝ) (1/10000), ∀ η : ℝ,
      ∀ p ∈ Icc (d/2) d, ∀ q ∈ Icc w (2*w),
        |ringExperiment ρ δ η N (D.quad dom z) - D.compactRing z p q ρ δ η N| < ε := by
  let r := (5/4:ℝ)
  have pos : 0 < (2:ℝ)^r := by positivity
  obtain ⟨d,w,M,ds,dw,small,price⟩ := critical_interior_read gp (div_pos ep pos)
    (lt_min ap (show (0:ℝ) < 1/16 by norm_num))
  refine ⟨d,w,max M 20000,ds,dw,small.trans (min_le_left ..),?_⟩
  intro N mn V dom lo hi D z f m t l ρ rs δ δs η p hp q hq
  obtain ⟨big,np⟩ := max_le_iff.mp mn
  have npos : 0 < N := by linarith only [np]
  have pay := D.conditional_compact_read dom (div_pos ep pos)
    (price dom (big.trans lo) D z f m t l) dw (small.trans (min_le_right ..))
    np lo rs δs.1 δs.2 η hp hq
  have fac : 0 < (radius V/N)^r := Real.rpow_pos_of_pos (div_pos D.pos npos) _
  have bound : (radius V/N)^r ≤ (2:ℝ)^r := Real.rpow_le_rpow
    (div_pos D.pos npos).le ((div_le_iff₀ npos).mpr hi) (by unfold r; norm_num)
  unfold ringExperiment compactRing
  change |(_ : ℝ) * (radius V/N)^r - (_ : ℝ) * (radius V/N)^r| < ε
  rw [← sub_mul,abs_mul,abs_of_pos fac]
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_lt ((lt_div_iff₀ pos).mp pay)

#print axioms conditional_compact_read
#print axioms uniform_compact_ring_experiment
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
