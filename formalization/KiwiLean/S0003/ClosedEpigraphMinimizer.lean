import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace KiwiLean.S0003
open Set
noncomputable section

variable {H : Type*} [TopologicalSpace H]

def energyFiber (G : Set (H × ℝ)) (u : H) : Set ℝ := {t | (u,t) ∈ G}

def energySublevel (G : Set (H × ℝ)) (a : ℝ) : Set H :=
  {u | ∃ t ≤ a, (u,t) ∈ G}

def closedEnergy (G : Set (H × ℝ)) (u : H) : ℝ :=
  sInf (energyFiber G u)

/-- A finite-domain fibre of the genuinely closed energy graph attains its
infimum. No ambient lower semicontinuity or an abstract form is supplied. -/
theorem closedEnergy_mem (G : Set (H × ℝ)) (hG : IsClosed G)
    (hpos : ∀ u t, (u,t)∈G → 0≤t) (u : H) (hu : (energyFiber G u).Nonempty) :
    (u,closedEnergy G u)∈G := by
  have HC : IsClosed (energyFiber G u) :=
    hG.preimage (continuous_const.prodMk continuous_id)
  have HB : BddBelow (energyFiber G u) := ⟨0,fun t ht => hpos u t ht⟩
  exact HC.csInf_mem hu HB

/-- Minimize the actual height of a closed nonnegative epigraph inside one
compact physical energy sublevel and the initial feasible budget. -/
theorem closed_epigraph_minimum (G : Set (H × ℝ)) (S : Set H)
    (hG : IsClosed G) (hS : IsClosed S)
    (hpos : ∀ u t, (u,t)∈G → 0≤t)
    (hcompact : ∀ a : ℝ, IsCompact (energySublevel G a))
    (hfeas : ∃ u∈S, ∃ t, (u,t)∈G) :
    ∃ u∈S, ∃ t, (u,t)∈G ∧ ∀ v∈S, ∀ s, (v,s)∈G → t≤s := by
  obtain ⟨u0,hu0,t0,ht0⟩ := hfeas
  let K := G ∩ (S ×ˢ Icc 0 t0)
  have HKc : IsClosed K := hG.inter (hS.prod isClosed_Icc)
  have HKsub : K ⊆ energySublevel G t0 ×ˢ Icc 0 t0 := by
    intro x hx
    exact ⟨⟨x.2,hx.2.2.2,hx.1⟩,hx.2.2⟩
  have HK : IsCompact K := ((hcompact t0).prod isCompact_Icc).of_isClosed_subset HKc HKsub
  have Hne : K.Nonempty := ⟨(u0,t0),ht0,hu0,hpos u0 t0 ht0,le_rfl⟩
  obtain ⟨x,hx,hmin⟩ := HK.exists_isMinOn Hne continuous_snd.continuousOn
  refine ⟨x.1,hx.2.1,x.2,hx.1,fun v hv s hs => ?_⟩
  by_cases H : s≤t0
  · exact hmin (show (v,s)∈K from ⟨hs,hv,hpos v s hs,H⟩)
  · exact hx.2.2.2.trans (le_of_not_ge H)

/-- Actual closed-energy minimizer in the finite-energy domain, not merely a
height bound on an auxiliary cone. -/
theorem closed_energy_rayleigh_minimum (G : Set (H × ℝ)) (S : Set H)
    (hG : IsClosed G) (hS : IsClosed S)
    (hpos : ∀ u t, (u,t)∈G → 0≤t)
    (hcompact : ∀ a : ℝ, IsCompact (energySublevel G a))
    (hfeas : ∃ u∈S, ∃ t, (u,t)∈G) :
    ∃ u∈S, (u,closedEnergy G u)∈G ∧
      ∀ v∈S, (energyFiber G v).Nonempty → closedEnergy G u≤closedEnergy G v := by
  obtain ⟨u,hu,t,ht,hmin⟩ := closed_epigraph_minimum G S hG hS hpos hcompact hfeas
  have hU : (u,closedEnergy G u)∈G := closedEnergy_mem G hG hpos u ⟨t,ht⟩
  have huInf : closedEnergy G u≤t :=
    csInf_le (show BddBelow (energyFiber G u) from ⟨0,fun t ht => hpos u t ht⟩) ht
  exact ⟨u,hu,hU,fun v hv hV => huInf.trans (hmin v hv _ (closedEnergy_mem G hG hpos v hV))⟩

#print axioms closedEnergy_mem
#print axioms closed_epigraph_minimum
#print axioms closed_energy_rayleigh_minimum
end
end KiwiLean.S0003
