import KiwiLean.S0007.HeavyClusters
import KiwiLean.S0007.QuotientMetric

/-! The canonical contraction has one vertex per heavy neighborhood cluster
and one vertex per remaining light vertex. Bounds on its spanning tree,
the sum of projected diameter errors, and missing light mass. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ)

def clusterActive (q : (heavyGraph G h).ConnectedComponent) : Prop :=
  ∃ x∈clusterFiber G h q, h≤G.degree x

def activeSize (q : (heavyGraph G h).ConnectedComponent) : ℕ := by
  classical
  exact if clusterActive G h q then (clusterFiber G h q).card else 0

def activeFlag (q : (heavyGraph G h).ConnectedComponent) : ℕ := by
  classical
  exact if clusterActive G h q then 1 else 0

lemma active_min_size (q : (heavyGraph G h).ConnectedComponent) :
    h*activeFlag G h q ≤ activeSize G h q := by
  classical
  by_cases he : clusterActive G h q
  · obtain ⟨x,hx,hh⟩ := he
    simpa [activeFlag,activeSize,show clusterActive G h q from ⟨x,hx,hh⟩] using heavy_min_fiber G h hx hh
  · simp [activeFlag,activeSize,he]

lemma fiber_diameter_allowance (hh : 0<h) (x y : V) (hxy : clusterMap G h x=clusterMap G h y) :
    G.dist x y ≤ 6*activeSize G h (clusterMap G h x)/h := by
  classical
  by_cases he : clusterActive G h (clusterMap G h x)
  · rw [activeSize,ite_eq_left he,Nat.le_div_iff_mul_le hh,Nat.mul_comm]
    exact heavy_fiber_diameter G h hxy
  · have hc := inactive_fiber_singleton G h (clusterMap G h x) (fun u hu hh ↦ he ⟨u,hu,hh⟩)
    have h := Finset.card_le_one.1 hc.le x ((mem_clusterFiber G _).2 rfl)
      y ((mem_clusterFiber G _).2 hxy.symm)
    simp [h]

variable [DecidableEq V]

/-- These integer equalities include the cases in which there are no
heavy clusters, or all the vertices belong to just one. -/
theorem contracted_counts :
    (Fintype.card (heavyGraph G h).ConnectedComponent) + (∑ q,activeSize G h q) =
      Fintype.card V + (∑ q,activeFlag G h q) ∧
    h*(∑ q,activeFlag G h q) ≤ ∑ q,activeSize G h q ∧
    (∑ q,activeSize G h q) ≤ Fintype.card V := by
  classical
  have full : ∑ q,(clusterFiber G h q).card = Fintype.card V := by
    simpa [clusterFiber] using Finset.sum_card_fiberwise_eq_card_filter univ univ (clusterMap G h)
  have one (q) : 1+activeSize G h q=(clusterFiber G h q).card+activeFlag G h q := by
    by_cases he : clusterActive G h q
    · simp [activeSize,activeFlag,he,Nat.add_comm]
    · have hq := inactive_fiber_singleton G h q (fun x hx hh ↦ he ⟨x,hx,hh⟩)
      simp [activeSize,activeFlag,he,hq]
  have sm := Finset.sum_congr (s₁:=Finset.univ) rfl fun q _ ↦ one q
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,full] at sm
  refine ⟨sm,?_,?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ active_min_size G h q
  · rw [← full]; apply Finset.sum_le_sum
    intro q _
    by_cases he : clusterActive G h q <;> simp [activeSize,he]

/-- For every connected graph and positive integer h there exists a concrete
quotient spanning tree on n−s+k vertices, charging at most 6s/h total
metric error simultaneously for every pair in the original graph. -/
theorem heavy_metric_tree (hc : G.Connected) (hh : 0<h) :
    ∃ T : SimpleGraph (heavyGraph G h).ConnectedComponent,
      T.IsTree ∧ ∀ x y, h * G.dist x y ≤ h * T.dist (clusterMap G h x) (clusterMap G h y) +
        6*∑ q,activeSize G h q := by
  classical
  let f := clusterMap G h
  let a := activeSize G h
  let b := fun q ↦ 6*a q/h
  have sur : Function.Surjective f := Quot.mk_surjective
  obtain ⟨T,_,ht,hD⟩ := quotient_spanning_tree G hc f sur b (fiber_diameter_allowance G h hh)
  refine ⟨T,ht,fun x y ↦ ?_⟩
  have hb : h*(∑ q,b q) ≤ 6*∑ q,a q := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ ↦ by
      change h*(6*a q/h) ≤ 6*a q
      simpa only [Nat.mul_comm h] using (Nat.div_mul_le_self (6*a q) h)
  have hD' := Nat.mul_le_mul_left h (hD x y)
  rw [Nat.mul_add] at hD'
  exact hD'.trans (Nat.add_le_add_left hb _)

#print axioms heavy_metric_tree
#print axioms contracted_counts
end
end KiwiLean.S0007
