import KiwiLean.S0009.Transfer
import KiwiLean.S0009.GridMatch
import KiwiLean.S0009.Width

/-! Continuum-to-lattice transfer with either choice of comparison
event. The first mesh is spatial, the second temporal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]

theorem match_transfer (B : IsBrownianReal X P) (S : Simple μ)
    {A : Set Ω} {D : ℕ → Set Path} {x : ℝ} (xp : 0 < x)
    {L : Ω → ℝ → ℝ} {U : Ω → ℝ}
    (d : ∀ ω ∈ A, Density (sample X ω) (L ω) ∧ ∀ y, L ω y ≤ L ω (U ω))
    {c : ℝ} (p : 1-c < P.real A) (q : ∀ᶠ n in atTop, c ≤ μ.real (D n)) :
    ∃ n : ℕ, ∃ w ∈ D n, ∃ ω ∈ A, Transfer n x (U ω) w := by
  let a := 18*x
  have ap : 0 < a := by unfold a;positivity
  obtain ⟨b,hb,hb'⟩ := exists_between p
  let F (K : ℕ) := {ω ∈ A | Ready (sample X ω) (L ω) (U ω) x a K}
  have T : ∀ᶠ K : ℕ in atTop, b < P.real (F K) :=
    eventual_mass hb' (fun ω h => (d ω h).1.ready (d ω h).2 x ap)
  obtain ⟨K,H,kp,kl⟩ := (T.and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*x))))).exists
  obtain ⟨δ,dp,r⟩ := S.stable (Nat.cast_nonneg K) ap
    (by linarith : 0 < b-(1-c)) K
  obtain ⟨ε,ep,e1,e2,e3,e4,j⟩ := choose_resolution dp a kp
  let G (n : ℕ) := {w ∈ D n | (0 < n ∧ a ≤ √n ∧ 1 ≤ ε*√n) ∧ Stable n K a δ K w}
  have Q : ∀ᶠ n in atTop, 1-b ≤ μ.real (G n) := by
    filter_upwards [q,r,j] with n qn rn jn
    have V : D n ⊆ G n ∪ {w | ¬Stable n K a δ K w} := by
      intro w hw
      by_cases e : Stable n K a δ K w
      · exact Or.inl ⟨hw,jn,e⟩
      exact Or.inr e
    have Y := (qn.trans (measureReal_mono V)).trans (measureReal_union_le _ _)
    linarith
  obtain ⟨n,w,⟨g,⟨np,m,e5⟩,s⟩,ω,⟨o,f⟩,t⟩ :=
    grid_match B S (A := F K) (fun ω h => (d ω h.1).1.path)
      (by linarith : 1-(1-b) < P.real (F K)) Q ep
  exact ⟨n,w,g,ω,o,t.transfer np kp (d ω o).1 (d ω o).2 f xp rfl kl m
    dp s ep e1 e2 e3 e4 e5⟩

end KiwiLean.S0009
