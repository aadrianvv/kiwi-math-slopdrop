import KiwiLean.R412.EndpointCharges
import KiwiLean.R412.ProfileDensity

/-!
# R412 §§4–5: profiles on the actual finite chart quotient

This combines the finite chart construction with the no-wrap and
two-arc density estimates. The input bound on one profile net is only
against its own edge pseudometric, not the quotient. Both short and
long base edges are included. The ball statement allows the center
to be outside the edge support.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

variable {X B L I J : Type*} {A : Atlas X B L}

namespace Net

variable [Fintype J] (N : Net X J)

/-- A profile net can be carried either by a long link or by one
short-edge summand inside a cluster. The factor b restores the
normalization of the chart costs. -/
def Carried (S : StarData A) (b : ℝ) (U : Set X) : Prop :=
  (∃ e, N.left = A.gate e ∧ N.right = A.head e ∧
    (∀ x ∈ U, StarData.incident A e x) ∧
    ∀ x y, N.direct x y (b*pdist (S.edge e) x y)) ∨
  (∃ (c : B) (D : PseudoMetricSpace X), (∀ x ∈ U, A.tag x = c) ∧
    (∀ z w, pdist D z w ≤ pdist (S.short c) z w) ∧
    (∀ f, A.graph.src f = c → ∃ z, (z = N.left ∨ z = N.right) ∧ pdist D (A.gate f) z = 0) ∧
    ∀ x y, N.direct x y (b*pdist D x y))

theorem comparison_on_chart [Fintype L] [DecidableEq L] {S : StarData A}
    {b t : ℝ} {U : Set X} (hb : 0 ≤ b) (h : N.Carried S b U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) {p : Route L}
    (hp : A.path x y p) (hc : S.localMetric.chart.cost x y p ≤ t) :
    N.comparison x y (b*t) := by
  rcases h with ⟨e,hl,hr,hu,hc'⟩|⟨c,D,hu,hs,hg,hc'⟩
  · have hh := S.long_charge (hu x hx) (hu y hy) hp
    rw [← hl,← hr] at hh
    exact EndpointCharge.to_comparison N hb hh hc hc'
  · exact EndpointCharge.to_comparison N hb (S.short_charge hs hg (hu x hx) (hu y hy) hp)
      hc hc'

/-- Pair and ball conclusions for one net and a quotient metric π. -/
def ProfileControl (π : PseudoMetricSpace X) (b : ℝ) (U : Set X) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U,
    min |N.gamma x - N.gamma y| (N.period - |N.gamma x - N.gamma y|) ≤ b*pdist π x y ∧
    (|N.gamma x - N.gamma y| ≤ N.period/2 →
      ∀ j, |N.beta j x - N.beta j y| ≤ 2*N.norm*(b*pdist π x y))) ∧
  ∀ (z : X) (t : ℝ), 0 ≤ t → ∀ S : Set X, S.Nonempty → S ⊆ U →
    (∀ x ∈ S, pdist π z x ≤ 3*t) →
    ∃ color : X → Bool,
      (∀ x ∈ S, ∀ y ∈ S, |N.gamma x - N.gamma y| ≤ N.period/2 → color x = color y) ∧
      ∀ x ∈ S, ∀ y ∈ S, color x = color y →
        |N.gamma x - N.gamma y| ≤ 4*(b*(6*t)) ∧
          ∀ j, |N.beta j x - N.beta j y| ≤ 4*N.norm*(b*(6*t))

theorem Comparison.control {π : PseudoMetricSpace X} {b : ℝ} {U : Set X}
    (hb : 0 ≤ b) (h : ∀ x ∈ U, ∀ y ∈ U, N.comparison x y (b*pdist π x y)) :
    N.ProfileControl π b U := by
  constructor
  · intro x hx y hy
    exact ⟨N.circular (h x hx y hy),fun hs => (N.profile_seven (h x hx y hy) hs).2⟩
  · intro z t ht S hn hu hball
    apply N.unwrap_ball S hn (mul_nonneg hb (by linarith : 0 ≤ 6*t))
    intro x hx y hy
    have hh := pdist_tri π x z y
    rw [pdist_sym π x z] at hh
    have hm := mul_le_mul_of_nonneg_left (show pdist π x y ≤ 6*t by
      linarith [hball x hx,hball y hy]) hb
    rcases h x (hu hx) y (hu hy) with hd|⟨p,q,hp,hq,h₁,h₂⟩
    · exact Or.inl ⟨hd.1.trans hm,fun j => (hd.2 j).trans hm⟩
    · exact Or.inr ⟨p,q,hp,hq,h₁.trans hm,fun j => (h₂ j).trans hm⟩

end Net

/-- A common minimizing route, with profile control simultaneously
for every net carried by any one of the finite coordinate families. -/
theorem chart_quotient_profiles [Fintype L] [DecidableEq L] [Fintype I] [Nonempty I]
    (S : I → StarData A) (hc : ∀ x y, ∃ p, A.path x y p) :
    ∃ (π : PseudoMetricSpace X) (best : X → X → Route L),
      (∀ x y, best x y ∈ Route.candidates L ∧ A.path x y (best x y) ∧
        pdist π x y = commonMax (fun i => (S i).localMetric.chart) x y (best x y) ∧
        ∀ i, (S i).localMetric.chart.cost x y (best x y) ≤ pdist π x y) ∧
      (∀ x y p, A.path x y p →
        pdist π x y ≤ commonMax (fun i => (S i).localMetric.chart) x y p) ∧
      ∀ (i : I) (J : Type*) [Fintype J] (N : Net X J) (b : ℝ) (U : Set X),
        0 ≤ b → N.Carried (S i) b U → N.ProfileControl π b U := by
  obtain ⟨π,best,h,hm⟩ := star_quotient S hc
  refine ⟨π,best,h,hm,?_⟩
  intro i J _ N b U hb hN
  apply Net.Comparison.control N hb
  intro x hx y hy
  exact N.comparison_on_chart hb hN hx hy (h x y).2.1 ((h x y).2.2.2 i)

end KiwiLean.R412
