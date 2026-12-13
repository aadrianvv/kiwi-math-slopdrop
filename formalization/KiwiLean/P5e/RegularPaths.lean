import KiwiLean.P5e.Replacement
import KiwiLean.P5e.ParentTest
import KiwiLean.P5e.PlaneProjection

/-! First half of regularity: every lineage admits a good surrogate
at all but an n/20 budget of levels. The oscillation test is separate. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Filter
noncomputable section

variable {N d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def admits (hn : 0 < N) (S : Set (WalkPath d)) : WalkPath d → ℕ → ℕ → Prop
  | _, 0, _ => True
  | f, n+1, k => ∀ i : Fin N,
    ((∃ g ∉ S, Preserves i f g) ∧ admits hn S (segment hn i f) n k) ∨
    (0 < k ∧ admits hn S (segment hn i f) n (k-1))

theorem admits_of_failures (H : BrownianMesh X μ B) (hn : 0 < N)
    (S : Set (WalkPath d)) (f : WalkPath d) (hf : f 0 = 0) {n k : ℕ}
    (h : ∀ u : ℕ → Fin N, Split.failures (childSplit H hn) S u f n ≤ k) :
    admits hn S f n k := by
  induction n generalizing f k with
  | zero => trivial
  | succ n ih =>
    rw [admits]
    intro i
    have hc : segment hn i f 0 = 0 := by
      change Real.sqrt N • (zoom hn f i 0 - zoom hn f i 0) = 0
      rw [sub_self,smul_zero]
    have he (u : ℕ → Fin N) :
        @ite ℕ (f ∈ (childSplit H hn i).outside S) (Classical.propDecidable _) 1 0 +
          Split.failures (childSplit H hn) S u (segment hn i f) n ≤ k := by
      let v : ℕ → Fin N := fun j ↦ Nat.casesOn j i u
      have hh := h v
      rw [Split.failures] at hh
      exact hh
    by_cases hw : f ∈ (childSplit H hn i).outside S
    · right
      have hj := he
      simp only [ite_eq_left hw] at hj
      refine ⟨by have := hj (fun _ ↦ i); omega,ih _ hc (fun u ↦ ?_)⟩
      have := hj u
      omega
    · left
      exact ⟨good_surrogate H hn i S f hf hw,
        ih _ hc (fun u ↦ by simpa only [ite_eq_right hw,zero_add] using he u)⟩

theorem parent_regular (A : VectorD d →L[ℝ] Plane) (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath d)).map (endpoint A) = planar 1) :
    ∀ᶠ R : ℕ in atTop, ∃ (hr : 0 < R^2) (ε : ℝ), 0 < ε ∧
      ∀ᵐ f ∂(B : Measure (WalkPath d)), ∀ᶠ n in atTop,
        admits hr {g | badParent R ε (project A g)} f n (n/20) := by
  filter_upwards [(projected_law A H h).parent_small,eventually_gt_atTop 0] with R he hr
  obtain ⟨ε,hε,hp⟩ := he
  have hn : 0 < R^2 := by positivity
  refine ⟨hn,ε,hε,?_⟩
  filter_upwards [H.start,uniform_failures H hn _ hp] with f hf hu
  filter_upwards [hu] with n hh
  exact admits_of_failures H hn _ f hf hh

#print axioms parent_regular
end
end KiwiLean.P5e.Pieces