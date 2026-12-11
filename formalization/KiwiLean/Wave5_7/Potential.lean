import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace KiwiLean.Wave5_7

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (potential : V → ℤ) (step : ℤ)
    (hstep : ∀ {a b}, G.Adj a b → potential b - potential a ≤ step)

include hstep
theorem walk_potential_le {a b : V} (p : G.Walk a b) :
    potential b - potential a ≤ step * p.length := by
  induction p with
  | nil => simp
  | @cons a v b h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have H := hstep h
    linarith

/-- A saturated walk across a cut must use a designated edge if that is
the only tight edge directed from the start side to the finish side. -/
theorem tight_walk_forces_edge (cut : V → Bool) (e : Sym2 V)
    (hcut : ∀ {a b}, G.Adj a b → potential b - potential a = step →
      cut a = false → cut b = true → s(a,b) = e)
    {a b : V} (ha : cut a = false) (hb : cut b = true)
    (p : G.Walk a b) (hP : potential b - potential a = step * p.length) :
    e ∈ p.edges := by
  induction p with
  | nil => simp [ha] at hb
  | @cons a v b h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hP
    have H := hstep h
    have H' := walk_potential_le potential step hstep p
    have hv : potential v - potential a = step := by linarith
    have ht : potential b - potential v = step * p.length := by linarith
    by_cases hV : cut v = true
    · exact List.mem_cons.mpr (Or.inl (hcut h hv ha hV).symm)
    · exact List.mem_cons.mpr (Or.inr (ih (Bool.eq_false_iff.mpr hV) hb ht))

theorem small_connected_subgraph_forces_edge [Finite V] {H : SimpleGraph V} [Fintype H.edgeSet]
    (hHG : H ≤ G) (cut : V → Bool) (e : Sym2 V)
    (hcut : ∀ {a b}, G.Adj a b → potential b - potential a = step →
      cut a = false → cut b = true → s(a,b) = e)
    {a b : V} (ha : cut a = false) (hb : cut b = true) (n : ℕ)
    (hReach : H.Reachable a b) (hcard : H.edgeFinset.card ≤ n)
    (hn : potential b - potential a = step * n) (hpos : 0 < step) : e ∈ H.edgeSet := by
  classical
  obtain ⟨p,hp,_⟩ := hReach.exists_path_of_dist
  have hL : p.length ≤ H.edgeFinset.card := by
    rw [← p.length_edges, ← List.toFinset_card_of_nodup (p.edges_nodup_of_support_nodup hp.support_nodup)]
    apply Finset.card_le_card
    intro x hx
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hx))
  have h' := walk_potential_le potential step hstep (p.map (.ofLE hHG))
  rw [SimpleGraph.Walk.length_map] at h'
  change potential b - potential a ≤ step * (p.length : ℤ) at h'
  rw [hn] at h'
  have hL' := hL.trans hcard
  have eq : p.length = n := by
    have hn' : (n : ℤ) ≤ p.length :=
      (mul_le_mul_iff_right₀ hpos).mp h'
    omega
  have he := tight_walk_forces_edge potential step hstep cut e hcut ha hb
    (p.map (.ofLE hHG)) (by simpa [eq] using hn)
  have he' : e ∈ p.edges := by
    simpa using he
  exact p.edges_subset_edgeSet he'

#print axioms small_connected_subgraph_forces_edge
end KiwiLean.Wave5_7
