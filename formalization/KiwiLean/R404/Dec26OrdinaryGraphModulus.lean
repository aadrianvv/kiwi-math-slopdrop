import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-! Compact pieces of a Borel graph have a uniform modulus in the
observed coordinate. No global continuity of the observable is needed. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Set Metric
variable {E Y : Type*} [MetricSpace E] [MetricSpace Y]

theorem compact_graph_modulus {K : Set (E × Y)} (c : IsCompact K)
    (fn : ∀ a ∈ K, ∀ b ∈ K, a.1 = b.1 → a.2 = b.2)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ K, ∀ b ∈ K, dist a.1 b.1 < δ → dist a.2 b.2 < ε := by
  let B : Set ((E × Y) × (E × Y)) := (K ×ˢ K) ∩ {z | ε ≤ dist z.1.2 z.2.2}
  have closed : IsClosed {z : (E × Y) × (E × Y) | ε ≤ dist z.1.2 z.2.2} := isClosed_le continuous_const (by fun_prop)
  have cb : IsCompact B := (c.prod c).inter_right closed
  by_cases some : B.Nonempty
  · obtain ⟨z,hz,least⟩ := cb.exists_isMinOn some (show ContinuousOn (fun z : (E × Y) × (E × Y) => dist z.1.1 z.2.1) B by fun_prop)
    have nz : z.1.1 ≠ z.2.1 := by
      intro eq
      have ss := fn z.1 hz.1.1 z.2 hz.1.2 eq
      have bad := hz.2
      change ε ≤ dist z.1.2 z.2.2 at bad
      rw [ss,dist_self] at bad
      exact pos.not_ge bad
    refine ⟨_,dist_pos.mpr nz,?_⟩
    intro a ka b kb ab
    by_contra! no
    exact ab.not_ge (least (show (a,b) ∈ B from ⟨⟨ka,kb⟩,no⟩))
  · refine ⟨1,zero_lt_one,?_⟩
    intro a ka b kb _
    by_contra! no
    exact some ⟨(a,b),⟨ka,kb⟩,no⟩

/-- A point close to the observed graph cannot give a discrepant second
read if its first coordinate is close to a *genuine* point of the same
compact graph. -/
theorem tube_reads {K : Set (E × Y)} (compact : IsCompact K)
    (fn : ∀ a ∈ K, ∀ b ∈ K, a.1 = b.1 → a.2 = b.2)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ K, ∀ b ∈ thickening r K, dist a.1 b.1 < r → dist a.2 b.2 < ε := by
  obtain ⟨δ,dp,sep⟩ := compact_graph_modulus compact fn (half_pos pos)
  let r := min (δ/3) (ε/3)
  have rp : 0 < r := lt_min (by positivity) (by positivity)
  have rd : r ≤ δ/3 := min_le_left .. 
  have re : r ≤ ε/3 := min_le_right ..
  refine ⟨r,rp,?_⟩
  intro a ka b byK close
  obtain ⟨u,ku,bu⟩ := mem_thickening_iff.mp byK
  have bu1 : dist b.1 u.1 < r := (le_max_left _ (dist b.2 u.2)).trans_lt bu
  have bu2 : dist b.2 u.2 < r := (le_max_right (dist b.1 u.1) _).trans_lt bu
  have fit : dist a.1 u.1 < δ := by linarith only [dist_triangle a.1 b.1 u.1,close,bu1,rd,dp]
  have far := sep a ka u ku fit
  rw [dist_comm b.2 u.2] at bu2
  linarith only [dist_triangle a.2 u.2 b.2,far,bu2,re,pos]

#print axioms tube_reads
end KiwiLean.R404.OrdinaryGraph
end

