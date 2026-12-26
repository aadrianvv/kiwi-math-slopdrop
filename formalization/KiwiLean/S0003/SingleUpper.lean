import KiwiLean.S0003.UpperTargets
import KiwiLean.S0003.ShrunkPair
import KiwiLean.S0003.AtlasSample

/-! The discarded sites may include the starting location. The
one-sided bound requires no separation of the start from the ball. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter MeasureTheory Polar Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {G : ι → Mesh α}
    {ζ V g κ J a x C H : ℝ} {r : ι → ℝ} {l : Filter ι}

theorem single_upper (hd : 3 ≤ d) (zp : 0 ≤ ζ) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0)) (hp : 0 ≤ H)
    (scale : ∀ᶠ i in l, (E i).cap = exp (-corrected d a (r i) x ζ))
    (models : ∀ᶠ i in l, ∀ j ∈ (G i).sites \ (E i).grid.sites,
      let u := level d a (r i) x
      let m := κ * shrunkRadius (r i) u ζ ^ (d-2)
      ∃ f : Killed F (fun _ : (↑({j} : Finset α)) => m) (d-2) V g C H J (r i),
        f.path 1 ≤ 1 ∧ f.path (V*u/(κ*r i^(d-2))) = (P i).real (A i j)) :
    ∀ᶠ i in l, ∀ j ∈ (G i).sites \ (E i).grid.sites,
      (P i).real (A i j) ≤ (E i).cap * 3 := by
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large (by omega : 0 < d) hr a)
  filter_upwards [hr.eventually self_mem_nhdsWithin,large.eventually (eventually_gt_atTop (2*ζ)),
    scale,models,upper F α hd vp gp kp hj hr C κ a x hp] with i rp hi eq model bound
  intro j hj
  let u := level d a (r i) x
  have pos : 0 < r i := rp
  have up : 0 < u := lt_of_le_of_lt (by positivity) hi
  obtain ⟨p,h,_⟩ := shrunk_bounds pos up zp hi.le
  obtain ⟨f,one,ev⟩ := model j hj
  let m := κ * shrunkRadius (r i) u ζ ^ (d-2)
  have size : (∑ _ : (↑({j} : Finset α)), m) = m := by simp
  have L := bound {j} (Finset.singleton_nonempty j) (fun _ => m)
    (size.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h _) kp.le)) f one
  rw [ev,size] at L
  have B : m * u / (κ*r i^(d-2)) = corrected d a (r i) x ζ := by
    change κ * shrunkRadius (r i) u ζ ^ (d-2) * u / _ = baseCost d u ζ
    rw [← scaled_ball d κ _ _ up]
    field_simp
  rw [eq,mul_comm _ (3:ℝ),← B]
  exact L

#print axioms single_upper
end KiwiLean.S0003.Green
