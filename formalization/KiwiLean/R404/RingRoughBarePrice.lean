import KiwiLean.R404.RingRoughBareGate
import KiwiLean.R404.Dec25CorridorPhysicalAprons

/-! The two clearance inequalities stabilize in the order required
for the ranked experiment. The only exceptional coarse scales form
one countable set, simultaneously for every tuple length. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def shellSignal {k : ℕ} (e γ δ a : ℝ) (y : Tuple k)
    (j : Fin k) (m : ℕ) (idx : GateIndex (32*m)) (pair : Bank k × Bank k) (n : ℕ) :=
  bareGate (points γ n y) (gateWidth a m n) ⌊δ*meshRadius n⌋₊ (microRadius e (meshRadius n)) j idx pair

def shellsClear {k : ℕ} (e γ δ a : ℝ) (y : Tuple k) (m : ℕ) :=
  ∀ᶠ n in atTop, let R := meshRadius n; let r := gateWidth a m n
    Clear (points γ n y) (32*m) r (m*r) ⌊δ*R⌋₊ (microRadius e R) ⌊3*a*R⌋₊

theorem clear_scales {e : ℝ} (ep : 0 < e) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ γ ∉ Z, 0 < γ → ∀ k : ℕ, ∀ᵐ y : Tuple k,
      ∀ a : ℝ, 0 < a → 3*a ≤ e → (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) →
        ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ m : ℕ, 4 ≤ m → shellsClear e γ δ a y m := by
  obtain ⟨Z,ct,good⟩ := Seam.physical_paint_aprons ep
  refine ⟨Z,ct,?_⟩
  intro γ out gp k
  filter_upwards [good γ out k] with y uniform
  intro a ap ae apart
  obtain ⟨b,bp,thick⟩ := uniform meshRadius (scale γ) mesh_pos (scale_pos γ) mesh_big
    (scale_big gp) (scale_ratio gp) 0
  have far (i j : Fin k) : ∀ᶠ n in atTop, i ≠ j →
      2*⌊3*a*meshRadius n⌋₊ < latticeDist (points γ n y i) (points γ n y j) := by
    by_cases same : i = j
    · exact Eventually.of_forall fun _ h => (h same).elim
    filter_upwards [(dist_limit gp y i j).eventually_const_lt (apart same)] with n high
    intro _
    have rp := mesh_pos n
    rw [lt_div_iff₀ rp] at high
    exact_mod_cast (show 2*(⌊3*a*meshRadius n⌋₊:ℝ) < (latticeDist (points γ n y i) (points γ n y j):ℝ)
      by linarith only [high,Nat.floor_le (show 0 ≤ 3*a*meshRadius n by positivity),mul_pos ap rp])
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds bp).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds] with δ dp db small
  intro m big
  filter_upwards [gate_scales ap ae small.le dp big,thick δ ⟨dp,db⟩,
    eventually_all.mpr fun i => eventually_all.mpr (far i)] with n size outer far
  refine ⟨size.1,size.2,fun {i j} => far i j,?_⟩
  intro i j
  obtain ⟨lo,hi,ne⟩ := outer i j
  change latticeDist (points γ n y i) (points γ n y j) + ⌊δ*meshRadius n⌋₊ <
    max 1 ⌊e*meshRadius n⌋₊ ∨ max 1 ⌊e*meshRadius n⌋₊ + ⌊δ*meshRadius n⌋₊ <
    latticeDist (points γ n y i) (points γ n y j)
  unfold points
  rcases ne.lt_or_gt with low | high
  · have := lo low; exact Or.inl (by omega)
  have := hi high; exact Or.inr (by omega)

theorem gate_of_shell {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {k m : ℕ} {e γ δ a : ℝ} {y : Tuple k}
    (clear : shellsClear e γ δ a y m) {j : Fin k} {idx : GateIndex (32*m)}
    (tests : ∀ pair, eventCauchy μ (fun n => G n ⁻¹' shellSignal e γ δ a y j m idx pair n))
    (σ : Fin k → Bool) :
    eventCauchy μ (fun n => G n ⁻¹' gateSignal e γ δ a y σ j m idx n) := by
  apply eventCauchy_approx
  intro ε ep
  refine ⟨_,eventCauchy_formula μ _ tests (bareAnswer σ idx.1),?_⟩
  filter_upwards [clear] with n ok
  have eq : G n ⁻¹' gateSignal e γ δ a y σ j m idx n =
      {ω | bareAnswer σ idx.1 (fun pair => decide (ω ∈ G n ⁻¹' shellSignal e γ δ a y j m idx pair n))} :=
    Set.ext fun ω => read_bare ok j idx σ (G n ω)
  rw [eq]
  simp [errors,ep.le]

#print axioms clear_scales
#print axioms gate_of_shell
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
