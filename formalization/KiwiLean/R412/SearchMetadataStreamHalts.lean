import KiwiLean.R412.UniformCount
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Real

/-! The finite first-exit formula is literally the failure mass under a single
infinite sequence of independent uniform packets, not just a collection of
incompatible finite experiments. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace KiwiLean.R412.PrivateGrid
variable (Ω:Type*) [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω]
def packetStream : Measure (ℕ→Ω) := Measure.infinitePi (fun _ : ℕ=>uniformOn (univ : Set Ω))
instance packetStream_probability : IsProbabilityMeasure (packetStream Ω) := by
  unfold packetStream; infer_instance

theorem packet_prefix_law (t:ℕ) :
    (packetStream Ω).map (fun ω (i:Fin t)=>ω i.val)=uniformOn (univ:Set (Fin t→Ω)) := by
  rw [packetStream,Measure.map_infinitePi_infinitePi_of_inj (P:=fun _:ℕ=>uniformOn (univ:Set Ω))
    (f:=fun i:Fin t=>i.val) Fin.val_injective,Measure.infinitePi_eq_pi]
  simpa only [Set.pi_univ] using
    (uniformOn_pi (f:=fun _:Fin t=>(univ:Set Ω))).symm

theorem packet_prefix_real (t:ℕ) (P:(Fin t→Ω)→Prop) :
    (packetStream Ω).real {ω|P (fun i=>ω i.val)} = prob P := by
  classical
  have E:=congrArg (fun μ:Measure (Fin t→Ω)=>μ {v|P v}) (packet_prefix_law Ω t)
  rw [Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet] at E
  change ((packetStream Ω) ((fun ω (i:Fin t)=>ω i.val) ⁻¹' {v|P v})).toReal = _
  rw [E,uniformOn_univ,Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_div]
  simp [prob,mass]

theorem ae_exit_of_counted_tails (P:(t:ℕ)→(Fin t→Ω)→Prop)
    (tail:Tendsto (fun t=>prob (P t)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂packetStream Ω,∃t,¬ P t (fun i=>ω i.val) := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (μ:=packetStream Ω)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds tail
  intro t
  rw [←packet_prefix_real Ω t (P t)]
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  by_contra ht
  exact h ⟨t,ht⟩
#print axioms packet_prefix_law
#print axioms packet_prefix_real
#print axioms ae_exit_of_counted_tails
end KiwiLean.R412.PrivateGrid
